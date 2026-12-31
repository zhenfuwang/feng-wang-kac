import FengWangKac.BoltzmannSeparationWindow

/-! # Uniform chaos with different bounds near and away from the diagonal -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Separation
open JointEntropyPair Sharp Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal Restart Dissipative
open Finset Screen
variable {K₁ : Pair → ℝ}
variable {K₀ : Pair → ℝ} {e₀ : ℕ → ℝ → ℝ}
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}
variable {z y₀ z₀' x₀' : State n} {W' : Rate} {i₀ : ℕ}
variable {ℓ : Filter ι} [ℓ.IsCountablyGenerated] {U₀ : ι → State n}
variable {D₀ H : Event → ℝ} {G₀ : Pair → ℝ} {e : Event} {Y₀ : Attempt n}

theorem Bound.affordable (he : Bound W u s T a J e₀) :
    Affordable logSize (fun r n => accumulated (payment a J e₀ r n) (T-s)) := by
  intro k hk
  have hz : Fast logSize (fun _ => 0) := by intro j _; simp
  have ha := (fast_cost hz (fun _ => le_rfl)).scale 16
  have hg := (Growing.fast_expense he.saving).scale 16
  have hb := (he.small.grow (fun n => integral_nonneg (fun _ => he.nonneg n _))
    (w₀ := fun n => (n:ℝ)^2) (fun _ _ => ⟨sq_nonneg _,le_rfl⟩)).scale 16
  have hc := (fast_sign hk).const_mul 3
  have hy := hg (3*k) (by omega)
  have hd := ha (3*k) (by omega)
  have hd' := hb (3*k) (by omega)
  simp only [Nat.mul_assoc 3] at hd hd' hy
  have ht := (((hc.add hy).add hd).const_mul (accumulated J (T-s))).add hd'
  simp only [add_zero,mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity)
    (integral_nonneg (he.pay_nonneg _ n))) ?_ ht
  filter_upwards with n
  refine le_trans (mul_le_mul_of_nonneg_left (he.pay (2*k*logSize n) n).le
    (by positivity : (0:ℝ) ≤ 2^(3*(k*logSize n)))) (le_of_eq ?_)
  unfold accumulated rateCost
  ring

theorem Bound.window (he : Bound W u s T a J e₀) (hm : Measurable (Function.uncurry u)) :
    Window W u s T logSize (fun t => 2050*J t) (payment a J e₀) := by
  refine ⟨he.finite.const_mul _,ae_of_all _ (fun t =>
    mul_nonneg (by norm_num) (he.positive t)),?_,he.affordable⟩
  intro k _
  filter_upwards [eventually_ge_atTop 2,he.split] with n hn hs
  refine ⟨(he.pay _ _).integrable,he.pay_nonneg _ _,?_⟩
  filter_upwards [hs] with t ht
  exact ht.pay (hm.comp ((measurable_const (a := t+s)).prodMk measurable_id)) hn
    (he.positive t) _

def Criterion (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) : Prop :=
  ∀ s T : ℝ, 0 < s → s < T → ∃ a J e₀, Bound (full b γ) u s T a J e₀

open LongTime Partial.Smoothing

/-- The slow component only needs a sublinear power bound on its square. -/
theorem chaos (h : P.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (he : Criterion b γ (version P φ)) :
    UniformChaos (particles hf.slice hb.folded hγ) u := by
  refine Dissipative.chaos h hf hb hγ ?_
  intro s T hs ht
  obtain ⟨a,J,e₀,hJ⟩ := he s T hs ht
  exact ⟨_,_,hJ.window (version_limit h).joint⟩

end Continuation.Fluctuation.Separation
end FengWangKac.Boltzmann
