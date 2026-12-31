import FengWangKac.BoltzmannMorreyClip

/-! # A dyadic bound for the exterior of the singular convolution -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
namespace Morrey

def shells (κ ν₀ : ℝ) := (2:ℝ)^κ / (1 - (2:ℝ)^(-ν₀))

theorem shells_pos (κ : ℝ) (hν : 0 < ν₀) : 0 < shells κ ν₀ :=
  div_pos (by positivity) (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hν)))

theorem shells_step (he : γ + κ = -ν₀) (hν : 0 < ν₀) (hr : 0 < r) (η : ℝ) :
    r^γ * (η*(2*r)^κ) + shells κ ν₀ * η * (2*r)^(-ν₀) = shells κ ν₀ * η * r^(-ν₀) := by
  have ht := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) (neg_lt_zero.mpr hν)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le,
      show r^γ * (η*(2^κ*r^κ)) = 2^κ * η * (r^γ*r^κ) by ring,
      ← Real.rpow_add hr,he,shells]
  have hn := (sub_pos.mpr ht).ne'
  field_simp
  ring

theorem sum (hγ : VerySoft γ) (he : γ + κ = -ν₀) (hν : 0 < ν₀)
    (hf : PositiveDensity f) (hc : Continuous f) (hs : 0 < s₀) (hη : 0 ≤ η)
    (hm : ∀ t, 0 < t → t ≤ s₀ → mass v t f ≤ η*t^κ)
    (hr : 0 < r) (hn : s₀/2 ≤ 2^n*r) (hi : Expected volume g B)
    (hp : ∀ z, 0 ≤ g z)
    (hlocal : ∀ z, ‖z‖ < r → ‖z‖^γ * f (v-z) ≤ g z) :
    Expected volume (fun z : Velocity => ‖z‖^γ * f (v-z))
      (B + shells κ ν₀ * η * r^(-ν₀) + (s₀/2)^γ) := by
  have hneg : γ ≤ 0 := by linarith [hγ.2]
  have hfar (t : ℝ) (ht : 0 < t) (z : Velocity) (hz : t ≤ ‖z‖) :
      ‖z‖^γ * f (v-z) ≤ t^γ * f (v-z) :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ht hz hneg) (hf.pos _).le
  have hlast {g : Velocity → ℝ} {r B : ℝ} (hr : 0 < r) (h : s₀/2 ≤ r)
      (hi : Expected volume g B) (hp : ∀ z, 0 ≤ g z)
      (hlocal : ∀ z, ‖z‖ < r → ‖z‖^γ * f (v-z) ≤ g z) :
      Expected volume (fun z : Velocity => ‖z‖^γ * f (v-z))
        (B + shells κ ν₀ * η * r^(-ν₀) + (s₀/2)^γ) := by
    have hsh := shells_pos κ hν
    have ha : Expected volume (fun z => f (v-z)) 1 :=
      ⟨(integrable_comp_sub_left _ v).mpr hf.integrable,by rw [integral_sub_left_eq_self,hf.mass]⟩
    have hd := hi.add (ha.scale (by positivity : 0 ≤ (s₀/2)^γ))
    refine (hd.trans ?_).mono (by fun_prop) (fun z => mul_nonneg (by positivity) (hf.pos _).le) ?_
    · rw [mul_one]
      exact add_le_add (le_add_of_nonneg_right (by positivity : 0 ≤ shells κ ν₀ * η * r^(-ν₀))) le_rfl
    intro z
    by_cases hz : ‖z‖ < r
    · exact le_add_of_le_of_nonneg (hlocal z hz) (mul_nonneg (by positivity) (hf.pos _).le)
    exact le_add_of_nonneg_of_le (hp _) (hfar _ (by positivity) _ (h.trans (le_of_not_gt hz)))
  induction n generalizing r g B with
  | zero => exact hlast hr (by simpa using hn) hi hp hlocal
  | succ n ih =>
    rcases le_total (s₀/2) r with h|h
    · exact hlast hr h hi hp hlocal
    have ht := hm (2*r) (by positivity) (by linarith)
    have ha : Expected volume (fun z => localPart v (2*r) f (v-z)) (η*(2*r)^κ) :=
      ⟨(integrable_comp_sub_left _ v).mpr (local_expected hf v (2*r)).integrable,
        by rw [integral_sub_left_eq_self]; exact ht⟩
    have hn' : s₀/2 ≤ 2^n*(2*r) := by rwa [pow_succ,mul_assoc] at hn
    have hg (z) : 0 ≤ r^γ * localPart v (2*r) f (v-z) :=
      mul_nonneg (by positivity) (local_nonneg hf _ _ _)
    rw [← shells_step he hν hr η,← add_assoc B]
    refine ih (by positivity) hn' (hi.add (ha.scale (by positivity : 0 ≤ r^γ)))
      (fun z => add_nonneg (hp z) (hg z)) ?_
    intro z hz
    rcases lt_or_ge ‖z‖ r with hl|hl
    · exact le_add_of_le_of_nonneg (hlocal _ hl) (hg _)
    refine le_add_of_nonneg_of_le (hp _) ?_
    have hx : v-z ∈ Metric.closedBall v (2*r) := by
      rw [Metric.mem_closedBall,dist_comm,dist_eq_norm,sub_sub_cancel]
      exact hz.le
    rw [localPart,indicator_of_mem hx]
    exact hfar _ hr z hl

end Morrey
end Continuation
end FengWangKac.Boltzmann
