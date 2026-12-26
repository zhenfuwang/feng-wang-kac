import FengWangKac.SharpFirstAdditive
import FengWangKac.SharpFirstDiagonal

/-!
# Time-dependent tests in a frozen weak equation

The evolution is tested with each fixed member of a family. A common
time-integrable majorant and continuity in the parameter allow passage
to the diagonal without a derivative of the test family.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff
namespace FengWangKac.Sharp.First

structure TestFamily (ψ : ℝ → Velocity → ℝ) (T : ℝ) : Prop where
  smooth : ∀ r ∈ Ioc 0 T, ContDiff ℝ ∞ (ψ r)
  compact : ∀ r ∈ Ioc 0 T, HasCompactSupport (ψ r)
  bounds : ∃ G H, ∀ r ∈ Ioc 0 T, FluxBounds (weight (ψ r)) G H
  continuous : ∀ v, ContinuousOn (fun r => gradient (ψ r) v) (Ioc 0 T)

structure FrozenLaw (g ψ : ℝ → Velocity → ℝ) (R : ℝ → ℝ → ℝ) (T : ℝ) : Prop where
  test : ∀ a b, 0 ≤ a → a < b → b ≤ T →
    IntegrableOn (fun s => R s b) (Ioc a b) ∧
    (∫ s in Ioc a b, R s b) =
      (∫ v, ψ b v * g b v) - ∫ v, ψ b v * g a v
  dominated : ∃ m, IntegrableOn m (Ioc 0 T) ∧
    ∀ᵐ s ∂volume.restrict (Ioc 0 T), ContinuousOn (R s) (Ioc 0 T) ∧
      ∀ r ∈ Ioc 0 T, ‖R s r‖ ≤ m s

variable {g f ψ χ : ℝ → Velocity → ℝ} {R S : ℝ → ℝ → ℝ} {T : ℝ}

theorem FrozenLaw.combine (h : FrozenLaw g ψ R T) (k : FrozenLaw f χ S T)
    {E : ℝ → ℝ} (he : ∀ a b, 0 ≤ a → a < b → b ≤ T →
      E b - E a ≤ ((∫ v, ψ b v * g b v) - ∫ v, ψ b v * g a v) +
        ((∫ v, χ b v * f b v) - ∫ v, χ b v * f a v)) (ht : 0 ≤ T) :
    IntervalIntegrable (fun s => R s s + S s s) volume 0 T ∧
    ∀ t ∈ Icc 0 T, E t - E 0 ≤ ∫ s in (0:ℝ)..t, R s s + S s s := by
  obtain ⟨m,hm,hR⟩ := h.dominated
  obtain ⟨l,hl,hS⟩ := k.dominated
  have hi (t) (hu : 0 < t) (hv : t ≤ T) :
      IntegrableOn (fun s => R s s + S s s) (Ioc 0 t) ∧
      E t - E 0 ≤ ∫ s in Ioc 0 t, R s s + S s s := by
    have hs : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right hv
    refine diagonal (B := fun s r => R s r + S s r) hu ?_ (IntegrableOn.mono_set (hm.add hl) hs) ?_
    · intro a b ha hab hb
      obtain ⟨ia,ea⟩ := h.test a b ha hab (hb.trans hv)
      obtain ⟨ib,eb⟩ := k.test a b ha hab (hb.trans hv)
      refine ⟨ia.add ib,?_⟩
      rw [integral_add ia ib,ea,eb]
      exact he a b ha hab (hb.trans hv)
    · apply ae_restrict_of_ae_restrict_of_subset hs
      filter_upwards [hR,hS] with s hr hq
      exact ⟨(hr.1.add hq.1).mono hs,fun r hh =>
        (norm_add_le _ _).trans (add_le_add (hr.2 r (hs hh)) (hq.2 r (hs hh)))⟩
  constructor
  · rcases ht.eq_or_lt with rfl | hT
    · exact IntervalIntegrable.refl
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (hi T hT le_rfl).1
  · intro t hu
    rcases hu.1.eq_or_lt with rfl | hv
    · simp
    rw [intervalIntegral.integral_of_le hv.le]
    exact (hi t hv hu.2).2

end FengWangKac.Sharp.First
