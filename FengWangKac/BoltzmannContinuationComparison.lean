import FengWangKac.BoltzmannContinuationVolume

/-! # Integrated lower comparison for the loss minus the displaced gain -/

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

def deficit (γ : ℝ) (f : Velocity → ℝ) (v : Velocity) (s : ℝ) :=
  ∫ x, (f v - f (v + recoil s x)) * f (partner v x) ∂spinLaw γ

theorem deficit_nonneg (γ : ℝ) (hf : PositiveDensity f) (hm : ∀ w, f w ≤ f v) (s : ℝ) :
    0 ≤ deficit γ f v s :=
  integral_nonneg fun _ => mul_nonneg (sub_nonneg.mpr (hm _)) (hf.pos _).le

theorem deficit_int (hγ : VerySoft γ) (hf : Decay.Background f C) (v : Velocity) (s : ℝ) :
    Integrable (fun x => (f v - f (v + recoil s x)) * f (partner v x)) (spinLaw γ) := by
  simp_rw [sub_mul]
  exact (hf.incoming_int hγ v).sub' (hf.moved_int hγ v s)

theorem deficit_eq (hγ : VerySoft γ) (hf : Decay.Background f C) (v : Velocity) (s : ℝ) :
    deficit γ f v s = f v * loss γ f v - ∫ x, Decay.moved f v s x ∂spinLaw γ := by
  unfold deficit loss Decay.moved
  simp_rw [sub_mul]
  rw [← integral_const_mul]
  exact integral_sub (hf.incoming_int hγ v) (hf.moved_int hγ v s)

theorem comparison (hγ : VerySoft γ) (hs : FoldAngle s) (hR : 0 < R)
    (hf : PositiveDensity f) (hc : Continuous f) (hm : ∀ w, f w ≤ f v)
    (hk : Expected volume (Relaxation.weight 2 f) K)
    (hb : Expected volume (fun v => f v^3) B) :
    1 ≤ (2*((1+R)^3 * bracket v^3)/f v) * deficit γ f v s +
      (1/R^2) * (K+B) + (8*R/(f v)^3) * ((tan (s/2)^3)⁻¹ * B) := by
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
  have hz := (recoil_expected γ v hs (by fun_prop) hb).scale (by positivity : 0 ≤ 8*R/(f v)^3)
  obtain ⟨hi',he⟩ := partner_volume γ v hc.measurable hf.integrable
  rw [hf.mass] at he
  have ht := (hh.add hx).add hz
  refine he.symm.trans_le ((integral_mono hi' ht.integrable ?_).trans ht.le)
  intro x
  exact clip hp hR (hf.pos _).le ⟨(hf.pos _).le,hm _⟩ (Spread.weight_nonneg γ x)
    (by positivity) (clip_weight hγ hR v x)

end Continuation

end FengWangKac.Boltzmann
