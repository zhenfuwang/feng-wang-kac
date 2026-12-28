import FengWangKac.BoltzmannAppendixJointJet

/-! # A negative spacetime minimum away from the initial slice -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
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
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

def FarNonnegative (u : ℝ → Velocity → ℝ) (T : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, ∀ t ∈ Icc (0:ℝ) T, ∀ v, r ≤ ‖v‖ → -δ ≤ u t v

theorem tail_small (hc : 0 ≤ C) (hd : 0 < δ) (hv : C/δ ≤ ‖v‖) :
    C * tail 8 v ≤ δ := by
  refine (mul_le_mul_of_nonneg_left (tail_anti (show 1 ≤ 8 by decide) v) hc).trans ?_
  rw [tail,pow_one,← div_eq_mul_inv,div_le_iff₀' (bracket_pos _)]
  exact (div_le_iff₀ hd).mp (hv.trans (norm_le_bracket v))

theorem far_of_tail (hc : 0 ≤ C) (h : ∀ t ∈ Icc (0:ℝ) T, ∀ v, -(C*tail 8 v) ≤ u t v) :
    FarNonnegative u T :=
  fun d hd => ⟨C/d,fun t ht v hv => (neg_le_neg (tail_small hc hd hv)).trans (h t ht v)⟩

set_option maxHeartbeats 500000 in
theorem negative_minimum (hc : ContinuousOn (Function.uncurry u)
    (Icc 0 T ×ˢ (univ : Set Velocity))) (hi : ∀ v, 0 ≤ u 0 v) (hl : FarNonnegative u T)
    (hs : s ∈ Icc (0:ℝ) T) (hv : u s v < 0) :
    ∃ t ∈ Ioc (0:ℝ) T, ∃ w, u t w < 0 ∧
      ∀ r ∈ Icc (0:ℝ) T, ∀ y, u t w ≤ u r y := by
  obtain ⟨R,hR⟩ := hl _ (neg_pos.mpr hv)
  let K := Metric.closedBall (0:Velocity) (max R ‖v‖)
  have hm : v ∈ K := by simp [K,Metric.mem_closedBall]
  have ht : IsCompact K := isCompact_closedBall _ _
  have hu : Icc 0 T ×ˢ K ⊆ Icc 0 T ×ˢ (univ : Set Velocity) :=
    fun _ hz => ⟨hz.1,mem_univ _⟩
  obtain ⟨⟨t,w⟩,⟨ht',_⟩,hmin⟩ := (isCompact_Icc.prod ht).exists_isMinOn
    ⟨(s,v),hs,hm⟩ (hc.mono hu)
  have he : u t w ≤ u s v := @hmin (s,v) ⟨hs,hm⟩
  have hp : 0 < t := lt_of_le_of_ne ht'.1 fun e => by
    subst t
    exact (hi w).not_gt (he.trans_lt hv)
  refine ⟨t,⟨hp,ht'.2⟩,w,he.trans_lt hv,?_⟩
  intro r hr y
  by_cases hy : y ∈ K
  · exact @hmin (r,y) ⟨hr,hy⟩
  rw [show K = Metric.closedBall (0:Velocity) (max R ‖v‖) from rfl,
    Metric.mem_closedBall,dist_zero_right,not_le] at hy
  exact he.trans (by simpa only [neg_neg] using hR r hr y ((le_max_left _ _).trans hy.le))

end Regularized
end Appendix

end FengWangKac.Boltzmann
