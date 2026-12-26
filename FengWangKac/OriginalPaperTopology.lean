import FengWangKac.OriginalPaper
import FengWangKac.LandauTopology

/-!
# The original results for solutions continuous in C₀ and L¹

Continuity into C₀ gives joint continuity by evaluation. Compact time
intervals then give finite uniform bounds for the density and its mass.
For smooth solutions of the coordinate equation the initial assumptions
therefore imply mass conservation and the Fisher estimate.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

variable {f g : ℝ → Velocity → ℝ}

theorem ContinuousLandauC0.joint (h : ContinuousLandauC0 f) :
    ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ) := by
  obtain ⟨u,hu,he⟩ := h
  have hc : ContinuousOn (fun z : ℝ × Velocity => (u z.1).toBCF) (Ici 0 ×ˢ univ) :=
    ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp_continuousOn
      (hu.comp continuous_fst.continuousOn fun _ hz => hz.1)
  exact (BoundedContinuousFunction.continuous_eval.comp_continuousOn
    (hc.prodMk continuous_snd.continuousOn)).congr fun z hz => (he _ hz.1 z.2).symm

theorem local_norms_of_continuity (hc : ContinuousLandauC0 f) (hi : ContinuousLandauL1 f) :
    LocallyBoundedLandau f := by
  intro T hT
  obtain ⟨A,hA⟩ := hc.ceiling T hT
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    (hi.mass.mono fun _ ht => ht.1)
  refine ⟨max A B,?_⟩
  intro t ht htT
  refine ⟨hi.integrable t ht.le,?_,fun v => (hA t ⟨ht.le,htT⟩ v).trans (le_max_left _ _)⟩
  exact (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]
    exact (hB t ⟨ht.le,htT⟩).trans (le_max_right _ _))

/-- Nonnegative solutions in the two continuity classes with the same
initial law agree pointwise in time and velocity. -/
theorem landau_unique_of_continuity {a : InitialBounds} (hi : InitialDensity a (f 0))
    (hf : ∀ t, 0 ≤ t → ∀ v, 0 ≤ f t v)
    (hc : ContinuousLandauC0 f) (hl : ContinuousLandauL1 f)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (he : ∀ t, 0 < t → ∀ v,
      deriv (fun s => f s v) t = landauContraction (f t) (f t) v + 8 * π * f t v ^ 2)
    (hg : ∀ t, 0 ≤ t → ∀ v, 0 ≤ g t v)
    (hc' : ContinuousLandauC0 g) (hl' : ContinuousLandauL1 g)
    (hs' : ContDiffOn ℝ ∞ (Function.uncurry g) (Ioi 0 ×ˢ univ))
    (he' : ∀ t, 0 < t → ∀ v,
      deriv (fun s => g s v) t = landauContraction (g t) (g t) v + 8 * π * g t v ^ 2)
    (h₀ : f 0 =ᵐ[volume] g 0) : EqOn f g (Ici 0) := by
  have hb := local_norms_of_continuity hc hl
  have hb' := local_norms_of_continuity hc' hl'
  exact (IsLandauSolution.of_local_norms hf hc.joint hs hb he).eqOn_of_local_norms
    (IsLandauSolution.of_local_norms hg hc'.joint hs' hb' he') hi hs hs' hb hb' h₀

/-- Theorems 1.3 and 1.5, Corollary 1.4 and Proposition 1.6 under
continuity in C₀ and L¹. All constants depend only on the initial bounds. -/
theorem original_paper_estimates_of_continuity (a : InitialBounds) :
    ∃ K > (0 : ℝ), ∃ D > (0 : ℝ), ∃ d > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ f, InitialDensity a (f 0) → (∀ t, 0 ≤ t → ∀ v, 0 ≤ f t v) →
      ContinuousLandauC0 f → ContinuousLandauL1 f →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) →
      (∀ t, 0 < t → ∀ v,
        deriv (fun s => f s v) t = landauContraction (f t) (f t) v + 8 * π * f t v ^ 2) →
      (∀ t, 0 ≤ t → ∀ v, c * exp (-C * ‖v‖ ^ 2) ≤ f t v ∧
        f t v ≤ C * exp (-c * ‖v‖ ^ 2) ∧ ‖logGradient (f t) v‖ ≤ C * bracket v ∧
        √(hessianSquare (logDensity (f t)) v) ≤ C * bracket v ^ 2) ∧
      ∀ {n : ℕ}, 0 < n →
        (∃ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F ∧
          F 0 = tensorDensity (f 0) ∧ UniqueWeakKacFrom F) ∧
        ∀ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F →
          F 0 =ᵐ[volume] tensorDensity (f 0) → OriginalRates K D d f F := by
  obtain ⟨K,hK,D,hD,d,hd,c,hc,C,hC,h⟩ := original_paper_estimates a
  refine ⟨K,hK,D,hD,d,hd,c,hc,C,hC,?_⟩
  intro f hi hp hu hl hs he
  have hb := local_norms_of_continuity hu hl
  obtain ⟨σ,hf⟩ := (IsLandauSolution.of_local_norms hp hu.joint hs hb he).exists_frame
  obtain ⟨hm,hI⟩ := (hf.local_norms_iff_mass_fisher hi hs).mp hb
  exact h f hi hp hu.joint hs (fun t ht => hm t ht.le)
    (.of_bound (I := a.I₀) (fun t ht => hI t ht.le)) he

end FengWangKac
