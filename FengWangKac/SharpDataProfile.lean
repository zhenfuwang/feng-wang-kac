import FengWangKac.SharpInitialData
import FengWangKac.FirstProfile
import FengWangKac.ShortFisherCoefficients
import FengWangKac.SharpSmooth

/-! # Uniform reference bounds from three initial parameters -/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff
namespace FengWangKac.Sharp

variable {l L G H T p M : ℝ}
variable {J K : ℝ} {f : Velocity → ℝ}

theorem fisher_le_score {a : InitialBounds} (hi : InitialDensity a f) :
    a.I₀ ≤ 4 * a.L₁^2 := by
  have hf : BasicData a.L₀ a.L₁ f :=
    ⟨hi.pos,hi.mass,hi.momentum,hi.energy,hi.gaussian,hi.log_diff,hi.gradient_bound⟩
  rw [← hi.fisher]
  exact (hf.fisher hi.gradient_diff.continuous).2

theorem data_profile (hL : 0 < L) (hJ : 0 < J) :
    ∃ l > (0:ℝ), ∃ U > (0:ℝ), ∀ {a : InitialBounds}, a.L₀ = L → a.L₁ = J →
      ∀ u, LocalLandauInputs a u → ∀ t, 0 ≤ t → GaussianProfile l U (u t) := by
  obtain ⟨A,hA,α,hα,hu⟩ :=
    LocalLandauInputs.uniform_gaussian_upper_basic (log L) (4*J^2) hL
  obtain ⟨l,hl,U,hU,hg⟩ := gaussian_profile_of_upper_first hJ hA hα
  refine ⟨l,hl,U,hU,?_⟩
  intro a h₀ h₁ u h
  have he : a.H₀ ≤ log L := by rw [← h₀]; exact h.initial.entropy_le_log_upper
  have hi : a.I₀ ≤ 4*J^2 := by rw [← h₁]; exact fisher_le_score h.initial
  exact hg h₁ u _ h.initial h.classical.choose_spec h.smooth
    h.score_continuous h.mass fun t ht => ae_of_all _ (hu he hi h₀ u h t ht)

theorem data_reference (hL : 0 < L) (hJ : 0 < J) (K : ℝ) :
    ∃ l > (0:ℝ), ∃ U > (0:ℝ), ∃ G > (0:ℝ), ∃ H > (0:ℝ),
      ∀ {a : InitialBounds}, a.L₀ = L → a.L₁ = J → a.L₂ = K →
      ∀ u, LandauUpperTrace a u → Reference l U G H u := by
  obtain ⟨l,hl,U,hU,hg⟩ := data_profile hL hJ
  obtain ⟨G,hG,hgrad⟩ := log_gradient_of_gaussian_first J hl hU
  let I := 3 * (K+J^2)^2 + 1
  have hI : 0 ≤ I := by unfold I; positivity
  obtain ⟨B,hB,hH⟩ := hessian_ratio_of_gaussian_trace hl hU hG.le hI
  refine ⟨l,hl,U,hU,G,hG,√B+G^2,by positivity,?_⟩
  intro a h₀ h₁ h₂ u h
  have hp := hg h₀ h₁ u h.local_inputs
  have hf := h.classical.choose_spec
  have h₁' := hgrad h₁ u _ h.initial hf h.smooth h.score hp
  have he : I = initialRatioBound a := by unfold I initialRatioBound; rw [h₁,h₂]
  have h₂' := hH u _ hf h.smooth (he.symm ▸ h.trace)
    (fun v => by rw [he]; exact (h.initial.ratio_lt v).le) hp h₁'
  obtain ⟨_,hd⟩ := LandauUpperTrace.classical_inputs a
  refine ⟨hl,hU,hp,?_,?_,hf.space,(hd u h).divergence⟩
  · intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · exact h.initial.differentiable
    exact (hf.space t ht).differentiable (by simp)
  intro t ht
  exact ⟨hG.le,by positivity,h.gradient_diff t ht,h₁' t ht,fun v =>
    Higher.logHessian_bound_of_ratio (h.pos t ht) (h.log_diff t ht) (h.gradient_diff t ht)
      (h₁' t ht v) (h₂' t ht v)⟩

end FengWangKac.Sharp
