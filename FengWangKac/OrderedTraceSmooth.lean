import FengWangKac.OrderedTraceBasic

/-!
# Finite joint regularity up to the initial time

Derivatives in velocity are tangent to the time half-space, so the
ordinary derivative of a spatial slice can be obtained by restricting
the derivative within that half-space. Joint C^m suffices for the
continuous trace of the whole order-m tensor and for initial jets.
-/

noncomputable section
open Set Filter
open scoped ContDiff

namespace FengWangKac.Ordered
open Higher HigherBernstein

variable {u : ℝ → Velocity → ℝ} {m : ℕ}

private theorem spatial_derivative_on_half_space
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → Velocity → E} {k : WithTop ℕ∞}
    (hs : ContDiffOn ℝ (k + 1) (Function.uncurry u) (Ici 0 ×ˢ univ)) :
    ContDiffOn ℝ k (fun z : ℝ × Velocity => fderiv ℝ (u z.1) z.2) (Ici 0 ×ˢ univ) := by
  let i := ContinuousLinearMap.inr ℝ ℝ Velocity
  have hud : UniqueDiffOn ℝ (Ici (0 : ℝ) ×ˢ (univ : Set Velocity)) :=
    (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hd := hs.differentiableOn (le_add_self : 1 ≤ k + 1)
  have hc := hs.fderivWithin (m := k) hud le_rfl
  apply (hc.clm_comp (contDiffOn_const (c := i))).congr
  intro z hz
  have hi : HasFDerivAt (fun w : Velocity => (z.1, w)) i z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  exact ((hd z hz).hasFDerivWithinAt.comp_hasFDerivAt_of_eq z.2 hi
    (Eventually.of_forall fun w => ⟨hz.1, mem_univ w⟩) rfl).fderiv


theorem partialD_closed (I : Word) {k : WithTop ℕ∞}
    (hs : ContDiffOn ℝ (k + I.length) (Function.uncurry u) (Ici 0 ×ˢ univ)) :
    ContDiffOn ℝ k (fun z : ℝ × Velocity => partialD I (u z.1) z.2) (Ici 0 ×ˢ univ) := by
  induction I generalizing k with
  | nil => simpa only [List.length_nil,Nat.cast_zero,add_zero,nil,Function.uncurry] using hs
  | cons i I ih =>
    have hh : k + (↑(i::I).length : WithTop ℕ∞) = k + 1 + I.length := by
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_assoc,add_comm (I.length : WithTop ℕ∞)]
    rw [hh] at hs
    have hd := spatial_derivative_on_half_space (u := fun t => partialD I (u t)) (ih hs)
    exact hd.clm_apply (contDiffOn_const (c := basis i))

theorem Jets.of_smooth_closed
    (hs : ContDiffOn ℝ m (Function.uncurry u) (Ici 0 ×ˢ univ)) : Jets m (u 0) := by
  intro I hi
  have hle : (1 : WithTop ℕ∞) + I.length ≤ m := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (Nat.cast_le.mpr (show 1 + I.length ≤ m by omega) :
        (↑(1 + I.length) : WithTop ℕ∞) ≤ m)
  have hc := partialD_closed I (hs.of_le hle)
  have hi' : ContDiff ℝ 1 (partialD I (u 0)) :=
    contDiffOn_univ.mp (hc.comp (contDiff_prodMk_right (0:ℝ)).contDiffOn
      fun _ _ => ⟨show (0:ℝ) ≤ 0 from le_rfl,mem_univ _⟩)
  exact hi'.differentiable le_rfl

theorem Trace.of_smooth_closed
    (hs : ContDiffOn ℝ m (Function.uncurry u) (Ici 0 ×ˢ univ))
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < u t v) : Trace m u := by
  have hsq : ContinuousOn (fun z : ℝ × Velocity => orderedSquare m (u z.1) z.2)
      (Ici 0 ×ˢ univ) := by
    unfold orderedSquare
    refine continuousOn_finset_sum _ fun I _ => ?_
    exact (partialD_closed (u := u) (k := 0) (List.ofFn I)
      (by simpa only [List.length_ofFn,zero_add] using hs)).continuousOn.pow 2
  exact hsq.div (hs.continuousOn.pow 2) fun z hz => pow_ne_zero _ (hp z.1 hz.1 z.2).ne'

end FengWangKac.Ordered
