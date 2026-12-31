import FengWangKac.BoltzmannContinuationCollision
import FengWangKac.BoltzmannCriticalLoss

/-! # High-velocity control of the collision partner and the recoil_bracket peak -/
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
namespace Critical

/-- At angles at most one eighth, a bounded partner implies that
the recoil_bracket velocity still carries a fixed fraction of the weight. -/
theorem recoil_bracket (hs : FoldAngle s) (ha : s ≤ 1/8) (v : Velocity) (x : Spin)
    (hx : bracket (partner v x) ≤ bracket v) :
    bracket v ≤ 2 * bracket (v + recoil s x) := by
  have h := norm_sub_le v (partner v x)
  rw [partner,sub_sub_cancel,spoke_norm] at h
  change |x.1| ≤ ‖v‖ + ‖partner v x‖ at h
  have ht : |x.1| ≤ 2 * bracket v := by
    linarith only [h,hx,norm_le_bracket v,norm_le_bracket (partner v x)]
  have hh : 2 * sin s ≤ 1/4 := by
    linarith only [Real.sin_le hs.1.le,ha]
  have he := (hs.recoil_le x).trans (mul_le_mul hh ht (abs_nonneg _) (by norm_num))
  have hv := bracket_le_dist_add v (v + recoil s x)
  rw [← dist_eq_norm,dist_self_add_right] at hv
  linarith only [he,hv]

def velocityCube (f : Velocity → ℝ) (v : Velocity) := bracket v^12 * f v^3

theorem scaled_cube (hf : PositiveDensity f) (v : Velocity) :
    f v^3 ≤ 2^12 * velocityCube f v := by
  have hb := bracket_ge_one v
  have hp := hf.pos v
  unfold velocityCube
  rw [← mul_assoc,← mul_pow]
  exact le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (show (1:ℝ) ≤ 2 * bracket v by linarith))

theorem cubic_clip (hM : 0 < M) (hR : 0 < R) (hY : 0 ≤ Y)
    (hZ : z₀ ∈ Icc 0 M) (hW : 0 ≤ x₀) (hU : 0 ≤ U) (h : X ≤ R → x₀ ≤ U)
    (hD : 0 < D) (ht : X ≤ R → D ≤ 2*B) :
    x₀*Y ≤ (2*U/M)*((M-z₀)*Y) +
      (1/R^2) * (x₀*(X^2*Y) + x₀*Y^3) +
      (8*R/(M*D^4)^3) * (x₀*(2^12 * (B^12*z₀^3))) := by
  have hz := hZ.1
  rcases le_total X R with hx|hx
  · apply (Continuation.clip hM hR hY hZ hW hU h).trans
    apply add_le_add le_rfl
    have hpow := pow_le_pow_left₀ hD.le (ht hx) 12
    rw [mul_pow] at hpow
    calc
      _ = (8*R/(M*D^4)^3) * (x₀ * (D^12 * z₀^3)) := by field_simp
      _ ≤ _ := by
        rw [← mul_assoc (2^12 : ℝ)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow (by positivity)) hW) (by positivity)
  · have hd := sub_nonneg.mpr hZ.2
    refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) ?_) (by positivity)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hx 2)
      (mul_nonneg hW hY),mul_nonneg hW (pow_nonneg hY 3)]

theorem cube_comparison (hγ : VerySoft γ) (hs : FoldAngle s) (hs' : s ≤ 1/8) (hR : 0 < R)
    (hf : PositiveDensity f) (hc : Continuous f) (hm : ∀ w, f w ≤ f v)
    (hk : Expected volume (Relaxation.weight 2 f) K) (hb : Expected volume (velocityCube f) B)
    (hvR : R ≤ bracket v) :
    1 ≤ (2*((1+R)^3 * bracket v^3)/f v) * deficit γ f v s +
      (1/R^2) * (K+2^12*B) +
      (8*R/(f v*bracket v^4)^3) * ((tan (s/2)^3)⁻¹ * (2^12*B)) := by
  have hp := hf.pos v
  have hv := bracket_pos v
  have hd : Decay.Background f (f v) :=
    ⟨hc,fun w => (hf.pos w).le,hm,hf.integrable,hf.mass.le⟩
  have hi : Expected (spinLaw γ) (fun x => (f v - f (v + recoil s x)) * f (partner v x))
      (deficit γ f v s) := ⟨deficit_int hγ hd v s,le_rfl⟩
  have hh := hi.scale (by positivity : 0 ≤ 2*((1+R)^3 * bracket v^3)/f v)
  have hd' := hb.scale (by positivity : (0:ℝ) ≤ 2^12)
  have hu : Expected volume (fun w => f w^3) (2^12*B) :=
    hd'.mono (by fun_prop) (fun w => pow_nonneg (hf.pos w).le _) (scaled_cube hf)
  have hk' := partner_expected γ v (by unfold Relaxation.weight bracket; fun_prop) hk
  have hb' := partner_expected γ v (by fun_prop) hu
  have hx := (hk'.add hb').scale (by positivity : 0 ≤ 1/R^2)
  have hz := (recoil_expected γ v hs (by unfold velocityCube bracket; fun_prop) hd').scale
    (by positivity : 0 ≤ 8*R/(f v*bracket v^4)^3)
  obtain ⟨hi',he⟩ := partner_volume γ v hc.measurable hf.integrable
  rw [hf.mass] at he
  have ht := (hh.add hx).add hz
  refine he.symm.trans_le ((integral_mono hi' ht.integrable ?_).trans ht.le)
  intro x
  exact cubic_clip hp hR (hf.pos _).le ⟨(hf.pos _).le,hm _⟩ (Spread.weight_nonneg γ x)
    (by positivity) (clip_weight hγ hR v x) hv
    (fun hx => recoil_bracket hs hs' v x (hx.trans hvR))

end Critical
end Continuation
end FengWangKac.Boltzmann
