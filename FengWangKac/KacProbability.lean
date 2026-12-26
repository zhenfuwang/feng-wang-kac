import FengWangKac.KacRadialTrajectory
import FengWangKac.KacRadialMass

/-!
# Probability solutions between two radial barriers

An integrable stationary density serves as the center and a second
positive radial weight controls the signed displacement. This constructs
a weak probability solution without postulating a Markov propagator.
Mass is recovered from smooth compact energy tests.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff

namespace FengWangKac.RadialWeight

variable {N : ℕ} (W R : RadialWeight N)

private theorem pair {g v : Configuration N → ℝ}
    (hg : Integrable g W.law) (hv : AEStronglyMeasurable v W.law)
    (hb : ∀ᵐ V ∂W.law, |v V| ≤ 1) :
    Integrable (fun V => g V * v V * W.density V) := by
  apply (W.integrable_iff (f := fun V => g V * v V)).mp
  refine hg.norm.mono' (hg.aestronglyMeasurable.mul hv) ?_
  filter_upwards [hb] with V hV
  rw [norm_mul,Real.norm_eq_abs (v V)]
  exact mul_le_of_le_one_right (norm_nonneg _) hV

theorem centered_integral {g v : Configuration N → ℝ}
    (hg : Integrable g W.law) (hr : Integrable g R.law)
    (hv : AEStronglyMeasurable v W.law) (hb : ∀ᵐ V ∂W.law, |v V| ≤ 1) :
    Integrable (fun V => g V * (R.density V + v V * W.density V)) ∧
    (∫ V, g V * (R.density V + v V * W.density V)) =
      (∫ V, g V * R.density V) + ∫ V, g V * v V ∂W.law := by
  have ha := R.integrable_iff.mp hr
  have hj := W.pair hg hv hb
  have he (V) : g V * (R.density V + v V * W.density V) =
      g V * R.density V + g V * v V * W.density V := by ring
  simp_rw [he]
  exact ⟨ha.add hj,by rw [integral_add ha hj,W.integral]⟩

theorem probability_solution {u : Configuration N → ℝ}
    (hu : AEStronglyMeasurable u W.law) (hb : ∀ᵐ V ∂W.law, |u V| ≤ 1)
    (ho : ∀ V, W.density V ≤ R.density V)
    (hm : (∫ V, R.density V + u V * W.density V) = 1) :
    ∃ F : ℝ → Configuration N → ℝ, IsWeakKacSolution F ∧
      F 0 = (fun V => R.density V + u V * W.density V) ∧
      ∀ t, ∀ᵐ V ∂volume, |F t V - R.density V| ≤ W.density V := by
  obtain ⟨v,h₀,hv,hw⟩ := W.trajectory hu hb
  let F := fun (t : ℝ) V => R.density V + v t V * W.density V
  have hb' (t : ℝ) : ∀ᵐ V ∂volume, |F t V - R.density V| ≤ W.density V := by
    filter_upwards [W.ae_iff.mp (hv t).2] with V h
    dsimp only [F]
    rw [add_sub_cancel_left,abs_mul,abs_of_pos (W.pos V)]
    exact mul_le_of_le_one_left (W.pos V).le h
  have hi (t : ℝ) : Integrable (F t) := by
    simpa only [one_mul,F] using (W.centered_integral R (integrable_const (1 : ℝ))
      (integrable_const (1 : ℝ)) (hv t).1 (hv t).2).1
  have hx (φ : Configuration N → ℝ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
      (t : ℝ) (ht : 0 ≤ t) :
      (∀ᵐ s ∂volume.restrict (Icc 0 t), Integrable (fun V => kacGenerator φ V * F s V)) ∧
      IntervalIntegrable (fun s => ∫ V, kacGenerator φ V * F s V) volume 0 t ∧
      (∫ V, φ V * F t V) = (∫ V, φ V * F 0 V) +
        ∫ s in (0 : ℝ)..t, ∫ V, kacGenerator φ V * F s V := by
    let x : KacTest.space N := ⟨φ,hφ,hk⟩
    have hp (s : ℝ) : (∫ V, φ V * F s V) =
        (∫ V, φ V * R.density V) + ∫ V, φ V * v s V ∂W.law :=
      (W.centered_integral R (W.test_integrable x) (R.test_integrable x)
        (hv s).1 (hv s).2).2
    have hg (s : ℝ) := W.centered_integral R (W.generator_integrable x)
      (R.generator_integrable x) (hv s).1 (hv s).2
    have he (s : ℝ) : (∫ V, kacGenerator φ V * F s V) =
        ∫ V, kacGenerator φ V * v s V ∂W.law := by
      refine (hg s).2.trans ?_
      have hz : (∫ V, kacGenerator φ V * R.density V) = 0 :=
        (kacGenerator_integral_weighted hφ hk R.smooth).2
      change (∫ V, kacGenerator φ V * R.density V) + _ = _
      rw [hz,zero_add]
    obtain ⟨hj,hj'⟩ := hw φ hφ hk t ht
    refine ⟨ae_of_all _ (fun s => (hg s).1),?_,?_⟩
    · simp_rw [he]
      exact hj
    · simp_rw [hp,he,hj',add_assoc]
  have hi₀ : F 0 = (fun V => R.density V + u V * W.density V) := by simp [F,h₀]
  refine ⟨F,⟨?_,?_,hx⟩,hi₀,hb'⟩
  · intro t _
    filter_upwards [hb' t] with V h
    linarith only [(abs_le.mp h).1,ho V]
  · intro t ht
    refine (integral_eq_of_compact_energy (hi t) (hi 0) ?_).trans (by rw [hi₀,hm])
    intro ψ hψ hk
    have h := (hx (ψ ∘ energy) (hψ.comp contDiff_energy) (hasCompactSupport_comp_energy hk)
      t ht).2.2
    simpa [kacGenerator_comp_energy (hψ.differentiable (by simp))] using h

end FengWangKac.RadialWeight
