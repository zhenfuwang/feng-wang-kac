import FengWangKac.BoltzmannHSUyRecoil
import FengWangKac.BoltzmannHSEzGrowth

/-! # Recoil at a fast peak controlled by a high polynomial moment -/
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
namespace Late
open Critical
variable {γ₀ γ₁ γ₂ : ℝ}

theorem fast_recoil (hm : M^2 ≤ D^j) (hd : 0 < D) (hB : D ≤ 2*B) (hz : z₀ ∈ Icc 0 M) :
    (D^j)^3 * z₀^3 ≤ 2^(4*j) * (B^(4*j)*z₀) := by
  have h₀ := hz.1
  have hi : z₀^2 ≤ D^j := (pow_le_pow_left₀ h₀ hz.2 _).trans hm
  calc
    _ = (D^j)^3 * z₀^2 * z₀ := by ring
    _ ≤ (D^j)^3 * D^j * z₀ := by gcongr
    _ = D^(4*j)*z₀ := by rw [← pow_succ,← pow_mul,Nat.mul_comm j]
    _ ≤ (2*B)^(4*j)*z₀ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le hB _) h₀
    _ = _ := by rw [mul_pow,mul_assoc]

theorem fast_clip (hM : 0 < M) (hR : 0 < R) (hY : 0 ≤ Y)
    (hZ : z₀ ∈ Icc 0 M) (hW : 0 ≤ x₀) (hU : 0 ≤ U) (h : X ≤ R → x₀ ≤ U)
    (hD : 0 < D) (hB : 0 < B) (ht : X ≤ R → D ≤ 2*B) (hm : M^2 ≤ D^j) :
    x₀*Y ≤ (2*U/M)*((M-z₀)*Y) +
      (1/R^2) * (x₀*(X^2*Y) + x₀*Y^3) +
      (8*R/(M*D^j)^3) * (x₀*(2^(4*j) * (B^(4*j)*z₀))) := by
  have hz := hZ.1
  rcases le_total X R with hx|hx
  · apply (Continuation.clip hM hR hY hZ hW hU h).trans
    apply add_le_add le_rfl
    calc
      _ = (8*R/(M*D^j)^3) * (x₀ * ((D^j)^3 * z₀^3)) := by field_simp
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (fast_recoil hm hD (ht hx) hZ) hW) (by positivity)
  · have hd := sub_nonneg.mpr hZ.2
    refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) ?_) (by positivity)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hx 2)
      (mul_nonneg hW hY),mul_nonneg hW (pow_nonneg hY 3)]

theorem fast_comparison (hγ : VerySoft γ) (hs : FoldAngle s) (hs' : s ≤ 1/8) (hR : 0 < R)
    (hf : PositiveDensity f) (hc : Continuous f) (hm : ∀ w, f w ≤ f v)
    (hk : Expected volume (Relaxation.weight 2 f) K) (hb : Expected volume (fun w => f w^3) B)
    (hP : Expected volume (Relaxation.weight (4*j) f) K') (hP' : 2^(4*j)*K' ≤ B)
    (hm' : f v^2 ≤ bracket v^j)
    (hvR : R ≤ bracket v) :
    1 ≤ (2*((1+R)^3 * bracket v^3)/f v) * deficit γ f v s +
      (1/R^2) * (K+B) +
      (8*R/(f v*bracket v^j)^3) * ((tan (s/2)^3)⁻¹ * (B)) := by
  have hp := hf.pos v
  have hv := bracket_pos v
  have hd : Decay.Background f (f v) :=
    ⟨hc,fun w => (hf.pos w).le,hm,hf.integrable,hf.mass.le⟩
  have hi : Expected (spinLaw γ) (fun x => (f v - f (v + recoil s x)) * f (partner v x))
      (deficit γ f v s) := ⟨deficit_int hγ hd v s,le_rfl⟩
  have hh := hi.scale (by positivity : 0 ≤ 2*((1+R)^3 * bracket v^3)/f v)
  have hd' := (hP.scale (by positivity : (0:ℝ) ≤ 2^(4*j))).trans hP'
  have hk' := partner_expected γ v (by unfold Relaxation.weight bracket; fun_prop) hk
  have hb' := partner_expected γ v (by fun_prop) hb
  have hx := (hk'.add hb').scale (by positivity : 0 ≤ 1/R^2)
  have hz := (recoil_expected γ v hs (by unfold Relaxation.weight bracket; fun_prop) hd').scale
    (by positivity : 0 ≤ 8*R/(f v*bracket v^j)^3)
  obtain ⟨hi',he⟩ := partner_volume γ v hc.measurable hf.integrable
  rw [hf.mass] at he
  have ht := (hh.add hx).add hz
  refine he.symm.trans_le ((integral_mono hi' ht.integrable ?_).trans ht.le)
  intro x
  exact fast_clip hp hR (hf.pos _).le ⟨(hf.pos _).le,hm _⟩ (Spread.weight_nonneg γ x)
    (by positivity) (clip_weight hγ hR v x) hv (bracket_pos _)
    (fun hx => recoil_bracket hs hs' v x (hx.trans hvR)) hm'

end Late
end Continuation
end FengWangKac.Boltzmann
