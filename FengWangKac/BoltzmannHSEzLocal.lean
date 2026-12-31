import FengWangKac.BoltzmannHSEzGrowth
import FengWangKac.BoltzmannCenterIntegrated

/-! # Converting the local Fisher estimate to a quantitative dissipation lower bound -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Critical
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}

variable {I : ℝ}

def LocalFisher (b : Angular) (γ ν₀ : ℝ) : Prop :=
  ∀ R K B : ℝ, ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
    ∀ {f : Velocity → ℝ} {c C a A L : ℝ} {v₀ : Velocity} {δ : ℝ},
      LogSlice f c C a A L →
      Expected volume (Relaxation.weight 2 f) K →
      Expected volume (fun v => f v ^ 3) B →
      Fisher.information f ≤ K → ‖v₀‖ ≤ R → δ ∈ Ioc (0:ℝ) (1/4) →
      (∫ v in closedBall v₀ δ, f v * ‖logGradient f v‖^2) ≤
        C₀ * (δ^ν₀ * Fisher.Center.diss b γ f + δ^2 +
          (δ^2)⁻¹ * (∫ v in closedBall v₀ (C₁*δ), f v))

theorem dissipation_scale (hν : 0 < ν₀) (hc : 0 < c) (hδ : 0 < δ)
    (hU : 0 < U) (hM : 0 < M) (hd : 0 ≤ d)
    (hr : 0 < r) (hR : r ≤ U/M) (hs : r ≤ min (1/4) (δ/(4*c)))
    (hx : x ≤ δ/(4*c)*r^2) (hl : δ ≤ c * (r^ν₀ * d + r^2 + (r^2)⁻¹*x)) :
    M^ν₀ ≤ (2*c*U^ν₀/δ) * d := by
  have h₁ := (le_min_iff.mp hs).2
  have h₂ : r ≤ 1 := (le_min_iff.mp hs).1.trans (by norm_num)
  have h₃ : (r^2)⁻¹*x ≤ δ/(4*c) := by
    rw [inv_mul_le_iff₀ (by positivity),mul_comm]
    exact hx
  have h₄ : r^2 ≤ δ/(4*c) := by
    rw [sq]
    exact (mul_le_of_le_one_right hr.le h₂).trans h₁
  have hi : δ ≤ 2*c*(r^ν₀*d) := by
    have he : c * (δ/(4*c)) = δ/4 := by field_simp
    linarith only [hl,he,mul_le_mul_of_nonneg_left h₃ hc.le,mul_le_mul_of_nonneg_left h₄ hc.le]
  have hh := hi.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr.le hR hν.le) hd) (by positivity))
  rw [Real.div_rpow hU.le hM.le] at hh
  have hm : 0 < M^ν₀ := by positivity
  field_simp at hh ⊢
  linarith only [hh]

theorem LocalFisher.height (h : LocalFisher b γ ν₀)
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (he : γ + ν₀ = -2) (hR : 0 < R) (K B I : ℝ) :
    ∃ M > (0:ℝ), ∃ P > (0:ℝ), ∀ ⦃c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄,
      LogSlice f c C a A L → Expected volume (Relaxation.weight 2 f) K →
      Expected volume (fun w => f w^3) B → Fisher.information f ≤ I →
      ∀ v, bracket v ≤ R → M ≤ f v → (∀ w, f w ≤ f v) → 0 < softQ b γ f v →
      f v^ν₀ ≤ P * Fisher.Center.diss b γ f := by
  obtain ⟨N,hN,δ,hδ,U,hU,hp⟩ := peak_gradient hb hγ he hR K B
  obtain ⟨C₀,C₁,h₀,h₁,hl⟩ := h R (max K I) B
  have hε : 0 < δ/(4*C₀) := by positivity
  obtain ⟨K',hk,hg⟩ := good_radius hε h₁ hU B
  have hk' := hU.trans_le hk
  let θ := min (1/4) (δ/(4*C₀))
  have hθ : 0 < θ := lt_min (by norm_num) hε
  refine ⟨max N (K'/θ),hN.trans_le (le_max_left _ _),2*C₀*K'^ν₀/δ,by positivity,?_⟩
  intro c C a A L f hf hK hB hi v hv hM hm hq
  have hv' := hf.density.pos v
  obtain ⟨r,hr,hm'⟩ := hg hf.density hB v (f v) hv'
  have hr' := (div_pos hU hv').trans_le hr.1
  have hs : r ≤ θ := by
    exact hr.2.trans ((div_le_iff₀ hv').mpr (by
      rw [mul_comm]
      exact (div_le_iff₀ hθ).mp ((le_max_right _ _).trans hM)))
  have hl' := hl hf (hK.trans (le_max_left _ _)) hB (hi.trans (le_max_right _ _))
    ((norm_le_bracket _).trans hv) ⟨hr',hs.trans (min_le_left _ _)⟩
  have hlow := hp hf hK hB v hv ((le_max_left _ _).trans hM) hm hq
  rw [gradient_integral hf] at hlow hl'
  have hi' := hlow.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set
    (amplitude_energy_int hf).integrableOn (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ fun _ hy => closedBall_subset_closedBall hr.1 hy)) (by norm_num))
  exact dissipation_scale hb.exponent.1 h₀ hδ hk' hv' (Fisher.Center.diss_nonneg b γ hf.density)
    hr' hr.2 hs hm' (hi'.trans hl')

end FengWangKac.Boltzmann.Continuation.Critical
