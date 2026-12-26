import FengWangKac.KacRadialWeight
import FengWangKac.KacDualDense
import FengWangKac.KacDual
import FengWangKac.KacEuler
import FengWangKac.KacResolventDual

/-!
# A bounded weak trajectory in the radial measure

The weighted dissipativity inequality gives a contraction on the range
of each resolvent. Extending it separately at every Euler step suffices
for the construction of a solution. We do not assume uniqueness or
existence for any initial law.
-/

noncomputable section
open MeasureTheory Filter
open scoped ContDiff

namespace FengWangKac.RadialWeight

variable {N : ℕ} (W : RadialWeight N)

theorem denseRange_test : DenseRange W.test := by
  intro f
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨g,hg,hk,hi,he⟩ := KacDual.smooth_dense W.law_ac f hε
  exact ⟨hi.toL1 g,⟨⟨g,hg,hk⟩,rfl⟩,he⟩

private theorem norm_test {f : Configuration N → ℝ} (hi : Integrable f W.law) :
    ‖hi.toL1 f‖ = ∫ V, |f V| * W.density V := by
  rw [L1.norm_eq_integral_norm,← W.integral (fun V => |f V|)]
  apply integral_congr_ae
  filter_upwards [hi.coeFn_toL1] with V hV
  rw [hV,Real.norm_eq_abs]

theorem dissipative {h : ℝ} (hh : 0 ≤ h) (x : KacTest.space N) :
    ‖W.test x‖ ≤ ‖W.test x - h • W.generator x‖ := by
  have hi := (W.test_integrable x).sub ((W.generator_integrable x).smul h)
  change ‖(W.test_integrable x).toL1 _‖ ≤ ‖hi.toL1 _‖
  rw [W.norm_test,W.norm_test]
  exact kacGenerator_dissipative_weighted (KacTest.smooth x) (KacTest.compact x) hh
    W.smooth (fun s hs => (W.positive s hs).le)

/-- Solve the signed equation with a bounded initial density relative to
the finite radial measure. The time slices retain the same bound. -/
theorem trajectory {u : Configuration N → ℝ} (hu : AEStronglyMeasurable u W.law)
    (hb : ∀ᵐ V ∂W.law, |u V| ≤ 1) :
    ∃ v : ℝ → Configuration N → ℝ, v 0 = u ∧
      (∀ t, AEStronglyMeasurable (v t) W.law ∧ ∀ᵐ V ∂W.law, |v t V| ≤ 1) ∧
      ∀ φ : Configuration N → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ t : ℝ, 0 ≤ t →
        IntervalIntegrable (fun s => ∫ V, kacGenerator φ V * v s V ∂W.law) volume 0 t ∧
        (∫ V, φ V * v t V ∂W.law) =
          (∫ V, φ V * v 0 V ∂W.law) + ∫ s in (0 : ℝ)..t, ∫ V, kacGenerator φ V * v s V ∂W.law := by
  obtain ⟨L,hL,h₀,h⟩ := implicit_euler W.test W.generator W.denseRange_test
    (fun h hh => KacDual.resolvent_step W.test W.generator h (W.dissipative hh.le))
    (KacDual.pairing hu hb) (KacDual.pairing_norm_le hu hb)
  choose v hv h₁ he using fun t => KacDual.represent (L t) (hL t)
  let z := Function.update v 0 u
  have hz (t : ℝ) : AEStronglyMeasurable (z t) W.law ∧ (∀ᵐ V ∂W.law, |z t V| ≤ 1) ∧
      ∀ (g : Configuration N → ℝ) (hg : Integrable g W.law),
        L t (hg.toL1 g) = ∫ V, g V * z t V ∂W.law := by
    by_cases ht : t = 0
    · subst t
      rw [show z 0 = u from Function.update_self _ _ _,h₀]
      exact ⟨hu,hb,fun _ hg => KacDual.pairing_toL1 hu hb hg⟩
    · rw [show z t = v t from Function.update_of_ne ht _ _]
      exact ⟨hv t,h₁ t,he t⟩
  refine ⟨z,Function.update_self _ _ _,fun t => ⟨(hz t).1,(hz t).2.1⟩,?_⟩
  intro φ hφ hk t ht
  let x : KacTest.space N := ⟨φ,hφ,hk⟩
  have hx (s) : L s (W.test x) = ∫ V, φ V * z s V ∂W.law :=
    (hz s).2.2 _ (W.test_integrable x)
  have hg (s) : L s (W.generator x) = ∫ V, kacGenerator φ V * z s V ∂W.law :=
    (hz s).2.2 _ (W.generator_integrable x)
  have ht' := h x t ht
  rw [← h₀,hx,hx] at ht'
  simp_rw [hg] at ht'
  exact ht'

end FengWangKac.RadialWeight
