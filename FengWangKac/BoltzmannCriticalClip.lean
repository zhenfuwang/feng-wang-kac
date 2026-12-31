import FengWangKac.BoltzmannContinuationCollision

/-! # Resolving high peaks on the angular scale set by a power integral -/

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

theorem clip (hρ : 0 < ρ) (hM : 0 < M) (hR : 0 < R) (hY : 0 ≤ Y)
    (hZ : z₀ ∈ Icc 0 M) (hW : 0 ≤ x₀) (hU : 0 ≤ U) (h : X ≤ R → x₀ ≤ U) :
    x₀*Y ≤ (2*U/M)*((M-z₀)*Y) +
      (1/R^2) * (x₀*(X^2*Y) + x₀*Y^3) + (8*R/(M^(ρ/3))^3) * (x₀*(2*z₀)^ρ) := by
  have hz := hZ.1
  have hd := sub_nonneg.mpr hZ.2
  have ha : 0 ≤ (2*U/M)*((M-z₀)*Y) := by positivity
  have hb : 0 ≤ (1/R^2) * (x₀*(X^2*Y) + x₀*Y^3) := by positivity
  have hc : 0 ≤ (8*R/(M^(ρ/3))^3) * (x₀*(2*z₀)^ρ) := by positivity
  by_cases hh : X ≤ R ∧ Y ≤ R
  · by_cases he : z₀ ≤ M/2
    · refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ hb) hc
      rw [div_mul_eq_mul_div,le_div_iff₀ hM]
      have hi := mul_le_mul (h hh.1) (show M ≤ 2*(M-z₀) by linarith) hM.le hU
      linarith only [mul_le_mul_of_nonneg_right hi hY]
    · refine le_add_of_nonneg_of_le (add_nonneg ha hb) ?_
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      have hi : (M^(ρ/3))^3 ≤ (2*z₀)^ρ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le,show (ρ / 3 * (3:ℕ)) = ρ by push_cast; ring]
        exact Real.rpow_le_rpow hM.le (by linarith) hρ.le
      have hi' := mul_le_mul hh.2 hi (by positivity) hR.le
      linarith only [mul_le_mul_of_nonneg_left hi' hW,show 0 ≤ R*x₀*(2*z₀)^ρ by positivity]
  · refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le ha ?_) hc
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have he : R^2 ≤ X^2 + Y^2 := by
      rcases not_and_or.mp hh with hx|hy
      · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ hR.le (le_of_not_ge hx) _) (sq_nonneg _)
      exact le_add_of_nonneg_of_le (sq_nonneg _) (pow_le_pow_left₀ hR.le (le_of_not_ge hy) _)
    linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hW hY)]

theorem comparison (hρ : 0 < ρ) (hγ : VerySoft γ) (hs : FoldAngle s) (hR : 0 < R)
    (hf : PositiveDensity f) (hc : Continuous f) (hm : ∀ w, f w ≤ f v)
    (hk : Expected volume (Relaxation.weight 2 f) K)
    (hb : Expected volume (fun v => f v^3) B)
    (hpow : Expected volume (fun w => (2*f w)^ρ) B) :
    1 ≤ (2*((1+R)^3 * bracket v^3)/f v) * deficit γ f v s +
      (1/R^2) * (K+B) + (8*R/(f v^(ρ/3))^3) * ((tan (s/2)^3)⁻¹ * B) := by
  have hp := hf.pos v
  have hv := bracket_pos v
  have hd : Decay.Background f (f v) :=
    ⟨hc,fun w => (hf.pos w).le,hm,hf.integrable,hf.mass.le⟩
  have hi : Expected (spinLaw γ) (fun x => (f v - f (v + recoil s x)) * f (partner v x))
      (deficit γ f v s) := ⟨deficit_int hγ hd v s,le_rfl⟩
  have hh := hi.scale (by positivity : 0 ≤ 2*((1+R)^3 * bracket v^3)/f v)
  have hk' := partner_expected γ v (by unfold Relaxation.weight bracket; fun_prop) hk
  have hb' := partner_expected γ v (by fun_prop) hb
  have hx := (hk'.add hb').scale (by positivity : 0 ≤ 1/R^2)
  have hz := (recoil_expected γ v hs (by fun_prop) hpow).scale (by positivity : 0 ≤ 8*R/(f v^(ρ/3))^3)
  obtain ⟨hi',he⟩ := partner_volume γ v hc.measurable hf.integrable
  rw [hf.mass] at he
  have ht := (hh.add hx).add hz
  refine he.symm.trans_le ((integral_mono hi' ht.integrable ?_).trans ht.le)
  intro x
  exact clip hρ hp hR (hf.pos _).le ⟨(hf.pos _).le,hm _⟩ (Spread.weight_nonneg γ x)
    (by positivity) (clip_weight hγ hR v x)

end Critical
end Continuation
end FengWangKac.Boltzmann
