import FengWangKac.OrderedInitialTrace

/-!
# Proposition 2.6 with no prescribed derivative trace

Induct on the maximal derivative order. Two successive Bernstein
comparisons give a rough local estimate at the new order. The coupled
second differences of the tensor two orders below then propagate its
initial weight on short intervals. This supplies the single upper
trace needed by the global maximum principle.
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac
open Ordered OrderedInitial Bernstein HigherBernstein

theorem Ordered.log_induction_of_initial {l L G A : ℝ} (m : ℕ) (hm : 0 < m)
    (hl : 0 < l) (hL : 0 < L) (hG : 0 < G) (hA : 0 ≤ A) :
    ∃ C > (0:ℝ), ∀ u σ, IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → GaussianProfile l L (u t)) →
      (∀ t, 0 ≤ t → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v) →
      Jets m (logDensity (u 0)) → LogBounds m A (u 0) →
      ∀ t, 0 ≤ t → LogBounds m C (u t) := by
  induction m,hm using Nat.le_induction with
  | base => exact ⟨G,hG,fun _ _ _ _ _ hgrad _ _ t ht => log_one (hgrad t ht)⟩
  | succ n hn ih =>
    obtain _|k := n
    · omega
    obtain ⟨Q,hQ,hq⟩ := ih
    obtain ⟨B,hB,hb⟩ := density_bounds (k+1) hQ.le
    obtain ⟨I,hI,hi⟩ := density_bounds (k+2) hA
    obtain ⟨P,hP,hp⟩ := positive_order_inequality_of_gaussian (k+2) (by omega) hl hL hG.le hB
    obtain ⟨C,hC,hc⟩ := log_induction_of_upper_trace (traceBound k I) (k+2)
      (by omega) hl hL hG hA
    refine ⟨C,hC,?_⟩
    intro u σ h hs hg hgrad hj hin
    have hpos (s) (ht : 0 ≤ s) := (hg s ht).pos
    have hlo := hq u σ h hs hg hgrad (hj.mono (Nat.le_succ _)) (hin.mono (Nat.le_succ _))
    have hlow (s) (ht : 0 ≤ s) : DensityBounds (k+1) B (u s) := by
      refine hb _ (hpos _ ht) ?_ (hlo s ht)
      rcases ht.eq_or_lt with rfl|ht
      · exact hj.mono (Nat.le_succ _)
      exact jets_of_smooth _ ((smooth_space hs ht).log fun v => (hpos _ ht.le v).ne')
    have hinit := hi (u 0) (hpos 0 le_rfl) hj hin
    have hd : Differential (k+2) P u σ :=
      fun s ht => hp u σ h hs s ht (hg s ht.le) (hgrad s ht.le)
        (fun j hj' => (hlow s ht.le).tuple j (Nat.le_of_lt_succ hj'))
    obtain ⟨K,c,d⟩ := OrderedInitial.data h hs hl hL hI hB hg
      (hj.density (hpos 0 le_rfl)) hinit hlow
    exact hc u σ h hs hg hgrad (d.trace hl hL hG hI hg hgrad hinit hP hd) hj hin

/-- Proposition 2.6 for initial derivatives through order m. The
constant is chosen before the solution, time and velocity. -/
theorem higher_logarithmic_estimates_of_local_norms (a : InitialBounds)
    {A : ℝ} (m : ℕ) (hm : 0 < m) (hA : 0 ≤ A) :
    ∃ C > (0:ℝ), ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      Jets m (logDensity (u 0)) →
      (∀ k, 0 < k → k ≤ m → ∀ v, logDerivativeNorm k (u 0) v ≤ A * bracket v ^ k) →
      ∀ t, 0 ≤ t → ∀ k, 0 < k → k ≤ m → ∀ v,
        logDerivativeNorm k (u t) v ≤ C * bracket v ^ k := by
  obtain ⟨l,hl,L,hL,G,hG,H,_,hg⟩ := LandauUpperTrace.uniform_estimates a
  obtain ⟨P,hP,hp⟩ := log_induction_of_initial m hm hl hL hG hA
  refine ⟨√(3 ^ m) * P,by positivity,?_⟩
  intro u σ hi h hs hb hj h₀ t ht
  have hu := hg u (h.upper_trace hi hs hb)
  exact (hp u σ h hs (fun s h' => (hu s h').1) (fun s h' => (hu s h').2.gradient)
    hj (.of_tensor h₀) t ht).tensor hP.le

/-- The same result with a separate initial constant at each order. -/
theorem higher_logarithmic_estimates_of_initial (a : InitialBounds)
    (m : ℕ) (hm : 0 < m) (L : ℕ → ℝ) :
    ∃ C > (0:ℝ), ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      Jets m (logDensity (u 0)) →
      (∀ k, 0 < k → k ≤ m → ∀ v, logDerivativeNorm k (u 0) v ≤ L k * bracket v ^ k) →
      ∀ t, 0 ≤ t → ∀ k, 0 < k → k ≤ m → ∀ v,
        logDerivativeNorm k (u t) v ≤ C * bracket v ^ k := by
  let A := ∑ k ∈ Finset.Icc 1 m, |L k|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨C,hC,hc⟩ := higher_logarithmic_estimates_of_local_norms a m hm hA
  refine ⟨C,hC,?_⟩
  intro u σ hi h hs hb hj h₀
  refine hc u σ hi h hs hb hj ?_
  intro k hk hk' v
  have hle : L k ≤ A := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun k => |L k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_Icc.mpr ⟨hk,hk'⟩))
  exact (h₀ k hk hk' v).trans
    (mul_le_mul_of_nonneg_right hle (pow_nonneg (bracket_pos v).le _))

end FengWangKac
