import FengWangKac.WeakLocalization
import FengWangKac.Equilibrium

/-!
# A signed perturbation of the stationary product Maxwellian

The generator commutes with multiplication by a smooth function of
total energy. Weight the difference of two solutions with the same
initial data. The signed perturbation has zero mass and the weak
equation follows by linearity as soon as the sum stays nonnegative.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.KacPerturbation

variable {N : ℕ} {F G : ℝ → Configuration N → ℝ} {ψ : ℝ → ℝ}

def perturb (ψ : ℝ → ℝ) (F G : ℝ → Configuration N → ℝ) (s : ℝ) (V : Configuration N) :=
  tensorDensity maxwellian V + ψ (energy V) * F s V - ψ (energy V) * G s V

theorem initial (ψ : ℝ → ℝ) (h : F 0 =ᵐ[volume] G 0) :
    perturb ψ F G 0 =ᵐ[volume] tensorDensity maxwellian := by
  filter_upwards [h] with V hV
  simp [perturb,hV]

private theorem test {φ D : Configuration N → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hi : Integrable D) :
    Integrable (fun V => φ V * D V) := by
  obtain ⟨B,hB⟩ := (show IsCompact (tsupport φ) from hc).exists_bound_of_continuousOn
    hφ.continuous.continuousOn
  refine hi.bdd_mul hφ.continuous.aestronglyMeasurable ⟨max B 0,fun V => ?_⟩
  by_cases hx : φ V = 0
  · simp [hx]
  exact (hB V (subset_tsupport φ hx)).trans (le_max_left _ _)

private theorem combine {φ χ : Configuration N → ℝ} {s : ℝ}
    (h : ∀ᵐ V ∂volume, χ V = ψ (energy V) * φ V)
    (hm : Integrable (fun V => φ V * tensorDensity maxwellian V))
    (hf : Integrable (fun V => χ V * F s V)) (hg : Integrable (fun V => χ V * G s V)) :
    Integrable (fun V => φ V * perturb ψ F G s V) ∧
    (∫ V, φ V * perturb ψ F G s V) =
      (∫ V, φ V * tensorDensity maxwellian V) + (∫ V, χ V * F s V) - ∫ V, χ V * G s V := by
  have he : (fun V => φ V * perturb ψ F G s V) =ᵐ[volume]
      fun V => φ V * tensorDensity maxwellian V + χ V * F s V - χ V * G s V := by
    filter_upwards [h] with V hV
    rw [perturb,hV]
    ring
  exact ⟨((hm.add hf).sub hg).congr he.symm,by
    rw [integral_congr_ae he, integral_sub (hm.add'' hf) hg, integral_add hm hf]⟩

theorem weak (hf : IsWeakKacSolution F) (hg : IsWeakKacSolution G)
    (h₀ : F 0 =ᵐ[volume] G 0) (hψ : ContDiff ℝ ∞ ψ)
    (hi : Integrable (fun V => ψ (energy V) * F 0 V))
    (hp : ∀ t, 0 ≤ t → ∀ᵐ V ∂volume, 0 ≤ perturb ψ F G t V) :
    IsWeakKacSolution (perturb ψ F G) := by
  have hM := maxwellian_stationary (N := N)
  refine ⟨hp,?_,?_⟩
  · intro t ht
    have he : (fun V => ψ (energy V) * F 0 V) =ᵐ[volume] fun V => ψ (energy V) * G 0 V := by
      filter_upwards [h₀] with V hV
      rw [hV]
    obtain ⟨h₁,e₁⟩ := hf.preservesEnergyLaw ht ψ hψ.continuous.measurable hi
    obtain ⟨h₂,e₂⟩ := hg.preservesEnergyLaw ht ψ hψ.continuous.measurable (hi.congr he)
    unfold perturb
    rw [integral_sub ((hM.integrable ht).add'' h₁) h₂, integral_add (hM.integrable ht) h₁,
      e₁,e₂,integral_congr_ae he,add_sub_cancel_right]
    exact hM.mass t ht
  · intro φ hφ hc t ht
    let χ := (ψ ∘ energy) * φ
    have hχ : ContDiff ℝ ∞ χ := (hψ.comp contDiff_energy).mul hφ
    have hk : HasCompactSupport χ := hc.mul_left
    obtain ⟨hm,im,em⟩ := hM.weak φ hφ hc t ht
    obtain ⟨hF,iF,eF⟩ := hf.weak χ hχ hk t ht
    obtain ⟨hG,iG,eG⟩ := hg.weak χ hχ hk t ht
    have hgen := kacGenerator_mul_energy_ae (N := N) (hψ.differentiable (by simp)) hφ
    have he : (fun s => ∫ V, kacGenerator φ V * perturb ψ F G s V) =ᵐ[volume.restrict (uIoc 0 t)]
        (fun s => (∫ V, kacGenerator φ V * tensorDensity maxwellian V) +
          (∫ V, kacGenerator χ V * F s V) - ∫ V, kacGenerator χ V * G s V) := by
      rw [uIoc_of_le ht]
      refine ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self ?_
      filter_upwards [hm,hF,hG] with s hms hfs hgs
      exact (combine (F := F) (G := G) (s := s) hgen hms hfs hgs).2
    refine ⟨?_,((im.add iF).sub iG).congr_ae he.symm,?_⟩
    · filter_upwards [hm,hF,hG] with s hms hfs hgs
      exact (combine (F := F) (G := G) (s := s) hgen hms hfs hgs).1
    · have htest (s) (hs : 0 ≤ s) := (combine (F := F) (G := G) (s := s)
        (ψ := ψ) (φ := φ) (χ := χ) (ae_of_all _ fun _ => rfl)
        (test hφ hc (hM.integrable hs)) (test hχ hk (hf.integrable hs))
        (test hχ hk (hg.integrable hs))).2
      rw [htest t ht,htest 0 le_rfl, intervalIntegral.integral_congr_ae_restrict he,
        intervalIntegral.integral_sub (im.add iF) iG,intervalIntegral.integral_add im iF,eF,eG]
      have hzero := (left_eq_add.mp em)
      rw [hzero]
      ring

end FengWangKac.KacPerturbation
