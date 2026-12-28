import FengWangKac.BoltzmannAppendixExtract

/-! # Uniform convergence on the full velocity space for the frozen trajectories -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ} {P : Velocity →L[ℝ] ℝ}

open Decay

theorem uniform_compact {X : Type*} [PseudoMetricSpace X] {S : Set X}
    {U : ℕ → X → ℝ} {P : X → ℝ} (hs : IsCompact S) (hK : 0 < K)
    (hu : ∀ n x y, |U n x - U n y| ≤ K*dist x y)
    (hp : ∀ x, Tendsto (fun n => U n x) atTop (𝓝 (P x))) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ S, |U n x-P x| ≤ ε := by
  have hl (x y) : |P x-P y| ≤ K*dist x y :=
    le_of_tendsto ((hp x).sub (hp y)).abs (Eventually.of_forall fun n => hu n x y)
  obtain ⟨F,_,hf,hb⟩ := hs.finite_cover_balls (show 0 < ε/4/K by positivity)
  have ht : ∀ᶠ n in atTop, ∀ y ∈ F, dist (U n y) (P y) < ε/2 :=
    (eventually_all_finite hf).mpr fun y _ => Metric.tendsto_nhds.mp (hp y) _ (half_pos he)
  filter_upwards [ht] with n hn x hx
  obtain ⟨y,hy,hr⟩ := mem_iUnion₂.mp (hb hx)
  have hd := (lt_div_iff₀' hK).mp (Metric.mem_ball.mp hr)
  have hh := hn y hy
  rw [Real.dist_eq] at hh
  have ha := abs_sub_le (U n x) (U n y) (P x)
  have hc := abs_sub_le (U n y) (P y) (P x)
  rw [abs_sub_comm (P y)] at hc
  linarith only [ha,hc,hd,hh,hu n x y,hl x y]

theorem slice_far (h : LogSlice f c C a A L) (he : 0 < ε)
    (hv : C*polynomialPrice a 1 / ε ≤ ‖v‖) : |f v| ≤ ε := by
  rw [abs_of_pos (h.density.pos v)]
  refine (slice_decay h 1 v).trans ?_
  rw [tail,pow_one,← div_eq_mul_inv,div_le_iff₀ (bracket_pos _)]
  exact (div_le_iff₀' he).mp (hv.trans (norm_le_bracket v))

theorem Converges.uniform (h : Converges flows stops u)
    (hw : ∀ n, Window (rates n) (flows n) (stops n) c C a A L)
    (hk : RateLimit b γ rates) (hb : b.Folded) (hγ : VerySoft γ) (T : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ∀ v, |extended flows stops n t v-u t v| ≤ ε := by
  let r := C*polynomialPrice a 1/(ε/2)
  have hc := (isCompact_Icc (a := (0:ℝ)) (b := T)).prod (isCompact_closedBall (0:Velocity) r)
  have hl := uniform_compact (U := fun n => Function.uncurry (extended flows stops n))
    (P := Function.uncurry u) hc ((hw 0).price_pos b γ)
    (fun n => (hw n).joint hb hγ (hk.below n)) (fun x => h x.1 x.2) he
  filter_upwards [hl] with n hn t ht v
  by_cases hv : r ≤ ‖v‖
  · exact (abs_sub _ _).trans ((add_le_add (slice_far ((hw n).frozen_slice t) (half_pos he) hv)
      (slice_far (h.slice hw t) (half_pos he) hv)).trans_eq (add_halves ε))
  exact hn (t,v) ⟨ht,by simpa [Metric.mem_closedBall] using (le_of_not_ge hv)⟩

theorem Converges.uniformlyOn (h : Converges flows stops u)
    (hw : ∀ n, Window (rates n) (flows n) (stops n) c C a A L)
    (hk : RateLimit b γ rates) (hb : b.Folded) (hγ : VerySoft γ) (T : ℝ) :
    TendstoUniformlyOn (fun n => Function.uncurry (extended flows stops n))
      (Function.uncurry u) atTop (Icc 0 T ×ˢ univ) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  filter_upwards [h.uniform hw hk hb hγ T (half_pos he)] with n hn x hx
  rw [dist_comm,Real.dist_eq]
  exact (hn x.1 hx.1 x.2).trans_lt (half_lt_self he)

end Appendix

end FengWangKac.Boltzmann
