import FengWangKac.BoltzmannAppendixJetBarrier

/-! # First contact of the gradient without a bound on the second derivative -/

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

def slopeTest (f g : Velocity → ℝ) (v ξ : Velocity) (K : ℝ) :=
  g v / f v + (2 * slope f v ξ * slopeSpeed f g v ξ) / K

structure SlopeTouch (f : Velocity → ℝ) (C s K : ℝ) (v ξ : Velocity) : Prop where
  one : 1 ≤ K
  cap : SlopeCap f C s K
  unit : ‖ξ‖ = 1
  contact : slope f v ξ = ‖slope f v‖
  equality : ‖slope f v‖^2 = K * height C s f v

def SlopeBound (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (C s M : ℝ) : Prop :=
  ∀ K v ξ, SlopeTouch f C s K v ξ →
    slopeTest f (Q (full b γ) f f) v ξ K ≤ M * bracket v^2

def jetRate (s M : ℝ) := M/s + 1

theorem jetRate_pos (hs : 0 < s) (hm : 0 ≤ M) : 0 < jetRate s M := by
  unfold jetRate
  positivity

theorem Weight.strict (h : Weight f c C s A) (hm : 0 ≤ M) (v : Velocity) :
    M * bracket v^2 < jetRate s M * height C s f v := by
  have hs := h.bounds.decay
  have ht := mul_le_mul_of_nonneg_left (h.coercive v) (div_nonneg hm hs.le)
  rw [← mul_assoc,div_mul_cancel₀ _ hs.ne'] at ht
  rw [jetRate,add_mul,one_mul]
  exact lt_add_of_le_of_pos ht (h.positive v)

/-- No constant from the second derivative enters this comparison. -/
theorem Orbit.slope_comparison (h : Orbit b γ u T s)
    (hb : ∀ t ∈ Icc (0:ℝ) T, TwoGaussians (u t) c C s A)
    (hm : 0 ≤ M) (hk : 4*s+1 < K) (hi : SlopeCap (u 0) C s L) (hl : L < K)
    (he : ∀ t ∈ Icc (0:ℝ) T, SlopeBound b γ (u t) C s M)
    (ht : t ∈ Icc (0:ℝ) T) : SlopeCap (u t) C s (jetCeiling K (jetRate s M) t) := by
  have hw (t) (hr : t ∈ Icc (0:ℝ) T) : Weight (u t) c C s A := ⟨hb t hr,h.smooth hr⟩
  have hs := h.parameter
  have hk' : 1 ≤ K := by linarith only [hk,hs]
  have hp := zero_lt_one.trans_le hk'
  obtain ⟨R,hr⟩ := h.exterior hb zero_lt_one
  intro v
  refine (jet_comparison (Y := fun t y => ‖slope (u t) y‖^2) (H := fun t => height C s (u t))
    (Z := fun t v => Q (full b γ) (u t) (u t) v / u t v)
    hp (jetRate_pos hs hm).le (h.joint_slope.norm.pow 2) (h.joint_height C)
    (fun _ ht => (hw _ ht).positive) (fun _ ht => h.height_time ht)
    (fun y => (hi y).trans_lt (mul_lt_mul_of_pos_right hl
      ((hw _ (left_mem_Icc.mpr h.time)).positive y)))
    ⟨R,fun r ht y hy => (hr r ht y hy).1.trans_lt
      (mul_lt_mul_of_pos_right hk ((hw _ ht).positive y))⟩ ?_ ht v).le
  intro r hr' D hD hcap w heq
  have ht' := Ioc_subset_Icc_self hr'
  obtain ⟨ξ,hξ,heξ⟩ := signed_max (slope (u r) w)
  have ha : SlopeTouch (u r) C s D w ξ := ⟨hk'.trans hD,hcap,hξ,heξ,heq⟩
  refine ⟨fun a => (slope (u a) w ξ)^2,2 * slope (u r) w ξ *
      slopeSpeed (u r) (Q (full b γ) (u r) (u r)) w ξ,?_,by simp only [heξ],?_,
      (he r ht' _ _ _ ha).trans_lt ((hw _ ht').strict hm w)⟩
  · intro a _
    have hl' := (slope (u a) w).le_opNorm ξ
    rw [hξ,mul_one] at hl'
    simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hl' 2
  convert (h.slope_time ht' w ξ).pow 2 using 1
  norm_num

end Regularized
end Appendix

end FengWangKac.Boltzmann
