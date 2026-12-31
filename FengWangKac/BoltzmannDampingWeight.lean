import FengWangKac.BoltzmannContinuationCollision

/-! # Preservation of the full kinetic weight in the angular deficit at a peak -/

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
namespace Damping

variable {γ₀ γ₁ γ₂ : ℝ}

theorem clip_weight (hγ : VerySoft γ) (hR : 0 < R) (v : Velocity) (x : Spin)
    (hx : bracket (partner v x) ≤ R) :
    Spread.weight γ x ≤ (1+R)^3 * bracket v ^ (-γ) := by
  have he : |x.1| ≤ (1+R)*bracket v := by
    have hi := norm_sub_le v (partner v x)
    rw [partner,sub_sub_cancel,spoke_norm] at hi
    change |x.1| ≤ ‖v‖ + ‖partner v x‖ at hi
    linarith only [hi,norm_le_bracket v,norm_le_bracket (partner v x),hx,
      mul_le_mul_of_nonneg_left (bracket_ge_one v) hR.le]
  have hv := (bracket_pos v).le
  have ha := Real.rpow_le_rpow (abs_nonneg _) he (by linarith [hγ.2] : 0 ≤ -γ)
  rw [Real.mul_rpow (by positivity) hv] at ha
  refine ha.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith [hγ.1])

theorem comparison (hγ : VerySoft γ) (hs : FoldAngle s) (hR : 0 < R)
    (hf : PositiveDensity f) (hc : Continuous f) (hm : ∀ w, f w ≤ f v)
    (hk : Expected volume (Relaxation.weight 2 f) K)
    (hb : Expected volume (fun v => f v^3) B) :
    1 ≤ (2*((1+R)^3 * bracket v ^ (-γ))/f v) * deficit γ f v s +
      (1/R^2) * (K+B) + (8*R/(f v)^3) * ((tan (s/2)^3)⁻¹ * B) := by
  have hp := hf.pos v
  have hv := bracket_pos v
  have hd : Decay.Background f (f v) :=
    ⟨hc,fun w => (hf.pos w).le,hm,hf.integrable,hf.mass.le⟩
  have hi : Expected (spinLaw γ) (fun x => (f v - f (v + recoil s x)) * f (partner v x))
      (deficit γ f v s) := ⟨deficit_int hγ hd v s,le_rfl⟩
  have hh := hi.scale (by positivity : 0 ≤ 2*((1+R)^3 * bracket v ^ (-γ))/f v)
  have hk' := partner_expected γ v (by unfold Relaxation.weight bracket; fun_prop) hk
  have hb' := partner_expected γ v (by fun_prop) hb
  have hx := (hk'.add hb').scale (by positivity : 0 ≤ 1/R^2)
  have hz := (recoil_expected γ v hs (by fun_prop) hb).scale (by positivity : 0 ≤ 8*R/(f v)^3)
  obtain ⟨hi',he⟩ := partner_volume γ v hc.measurable hf.integrable
  rw [hf.mass] at he
  have ht := (hh.add hx).add hz
  refine he.symm.trans_le ((integral_mono hi' ht.integrable ?_).trans ht.le)
  intro x
  exact clip hp hR (hf.pos _).le ⟨(hf.pos _).le,hm _⟩ (Spread.weight_nonneg γ x)
    (by positivity) (clip_weight hγ hR v x)

theorem lower (h : Cuts K B R A) (hγ : VerySoft γ) (hs : FoldAngle s)
    (hf : PositiveDensity f) (hc : Continuous f) (hm : ∀ w, f w ≤ f v)
    (hk : Expected volume (Relaxation.weight 2 f) K)
    (hb : Expected volume (fun v => f v^3) B) (ha : A/f v ≤ s) :
    damping R * f v / bracket v ^ (-γ) ≤ deficit γ f v s := by
  have hp := hf.pos v
  have hv := bracket_pos v
  have hR := h.radius
  have hi : 1/2 ≤ (2*((1+R)^3 * bracket v ^ (-γ))/f v) * deficit γ f v s := by
    linarith only [comparison hγ hs hR hf hc hm hk hb,h.errors hp hs ha]
  rw [div_mul_eq_mul_div,le_div_iff₀ hp] at hi
  have hv₀ : 0 < bracket v ^ (-γ) := by positivity
  unfold damping
  field_simp
  linarith only [hi]

end Damping
end Continuation
end FengWangKac.Boltzmann
