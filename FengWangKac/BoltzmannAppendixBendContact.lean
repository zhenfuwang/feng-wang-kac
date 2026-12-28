import FengWangKac.BoltzmannAppendixSlopeContact

/-! # Second derivative comparison after the independent gradient estimate -/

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

def bendTest (f g : Velocity → ℝ) (v ξ η : Velocity) (K : ℝ) :=
  g v / f v + bendSpeed f g v ξ η / K

structure BendTouch (f : Velocity → ℝ) (C s K : ℝ) (v ξ η : Velocity) : Prop where
  one : 1 ≤ K
  gradient : SlopeCap f C s K
  cap : BendCap f C s K
  left : ‖ξ‖ = 1
  right : ‖η‖ = 1
  contact : bend f v ξ η = K * height C s f v

def BendBound (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (C s M : ℝ) : Prop :=
  ∀ K v ξ η, BendTouch f C s K v ξ η →
    bendTest f (Q (full b γ) f f) v ξ η K ≤ M * bracket v^2

theorem SlopeCap.increase (h : SlopeCap f C s L) (hw : Weight f c C s A)
    (he : L ≤ K) : SlopeCap f C s K :=
  fun v => (h v).trans (mul_le_mul_of_nonneg_right he (hw.positive v).le)

theorem BendCap.increase (h : BendCap f C s L) (hw : Weight f c C s A)
    (he : L ≤ K) : BendCap f C s K :=
  fun v => (h v).trans (mul_le_mul_of_nonneg_right he (hw.positive v).le)

theorem Orbit.bend_comparison (h : Orbit b γ u T s)
    (hb : ∀ t ∈ Icc (0:ℝ) T, TwoGaussians (u t) c C s A)
    (hm : 0 ≤ M) (hk : 4*s+1 < K) (hi : BendCap (u 0) C s L) (hl : L < K)
    (hg : ∀ t ∈ Icc (0:ℝ) T, SlopeCap (u t) C s K)
    (he : ∀ t ∈ Icc (0:ℝ) T, BendBound b γ (u t) C s M)
    (ht : t ∈ Icc (0:ℝ) T) : BendCap (u t) C s (jetCeiling K (jetRate s M) t) := by
  have hw (t) (hr : t ∈ Icc (0:ℝ) T) : Weight (u t) c C s A := ⟨hb t hr,h.smooth hr⟩
  have hs := h.parameter
  have hk' : 1 ≤ K := by linarith only [hk,hs]
  have hp := zero_lt_one.trans_le hk'
  obtain ⟨R,hr⟩ := h.exterior hb zero_lt_one
  have hc := (continuous_norm (E := Bilinear)).comp_continuousOn h.joint_bend
  intro v
  refine (jet_comparison (Y := fun t y => ‖bend (u t) y‖) (H := fun t => height C s (u t))
    (Z := fun t v => Q (full b γ) (u t) (u t) v / u t v)
    hp (jetRate_pos hs hm).le hc (h.joint_height C)
    (fun _ ht => (hw _ ht).positive) (fun _ ht => h.height_time ht)
    (fun y => (hi y).trans_lt (mul_lt_mul_of_pos_right hl
      ((hw _ (left_mem_Icc.mpr h.time)).positive y)))
    ⟨R,fun r ht y hy => (hr r ht y hy).2.trans_lt
      (mul_lt_mul_of_pos_right hk ((hw _ ht).positive y))⟩ ?_ ht v).le
  intro r hr' D hD hcap w heq
  have ht' := Ioc_subset_Icc_self hr'
  obtain ⟨ξ,η,hξ,hη,heξ⟩ := bilinear_max (bend (u r) w)
  have ha : BendTouch (u r) C s D w ξ η :=
    ⟨hk'.trans hD,(hg r ht').increase (hw _ ht') hD,hcap,hξ,hη,heξ.trans heq⟩
  refine ⟨fun a => bend (u a) w ξ η,bendSpeed (u r) (Q (full b γ) (u r) (u r)) w ξ η,
    ?_,heξ,h.bend_time ht' w ξ η,(he r ht' _ _ _ _ ha).trans_lt ((hw _ ht').strict hm w)⟩
  intro a _
  have hl' := (bend (u a) w).le_opNorm ξ
  have hr'' := (bend (u a) w ξ).le_opNorm η
  rw [hξ,mul_one] at hl'
  rw [hη,mul_one,Real.norm_eq_abs] at hr''
  exact (le_abs_self _).trans (hr''.trans hl')

end Regularized
end Appendix

end FengWangKac.Boltzmann
