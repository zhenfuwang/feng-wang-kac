import FengWangKac.OrderedTraceInduction
import FengWangKac.OrderedTraceSmooth
import FengWangKac.HigherLogarithmic
import FengWangKac.InitialHessianBound
import FengWangKac.LandauUpperTraceRates

/-!
# Proposition 2.6 from one initial bound on the top tensor

The time-independent constant is uniform over the class of solutions.
Only the highest normalized square needs an upper trace. No lower
derivative traces or prescribed bounds on the local norms are needed.
Joint C^m regularity on the closed time half-space is one sufficient
condition for this trace.
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac
open Ordered

/-- A single one-sided bound on the order-m square suffices. -/
theorem higher_logarithmic_estimates_of_upper_trace (a : InitialBounds)
    {A : ℝ} (U : ℝ) (m : ℕ) (hm : 0 < m) (hA : 0 ≤ A) :
    ∃ C > (0:ℝ), ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      Jets m (logDensity (u 0)) →
      (∀ k, 0 < k → k ≤ m → ∀ v, logDerivativeNorm k (u 0) v ≤ A * bracket v ^ k) →
      Ordered.UpperTrace m u U →
      ∀ t, 0 ≤ t → ∀ k, 0 < k → k ≤ m → ∀ v,
        logDerivativeNorm k (u t) v ≤ C * bracket v ^ k := by
  obtain ⟨l,hl,L,hL,G,hG,H,_,hg⟩ := LandauUpperTrace.uniform_estimates a
  obtain ⟨P,hP,hp⟩ := log_induction_of_upper_trace U m hm hl hL hG hA
  refine ⟨√(3 ^ m) * P,by positivity,?_⟩
  intro u σ hi h hs hb hj h₀ ht t htime
  have hu := hg u (h.upper_trace hi hs hb)
  exact (hp u σ h hs (fun s h' => (hu s h').1) (fun s h' => (hu s h').2.gradient)
    ht hj (.of_tensor h₀) t htime).tensor hP.le

/-- The old continuity hypothesis can be restricted to the highest square. -/
theorem higher_logarithmic_estimates_of_top_trace (a : InitialBounds)
    {A : ℝ} (m : ℕ) (hm : 0 < m) (hA : 0 ≤ A) :
    ∃ C > (0:ℝ), ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      Jets m (logDensity (u 0)) →
      (∀ k, 0 < k → k ≤ m → ∀ v, logDerivativeNorm k (u 0) v ≤ A * bracket v ^ k) →
      Ordered.Trace m u →
      ∀ t, 0 ≤ t → ∀ k, 0 < k → k ≤ m → ∀ v,
        logDerivativeNorm k (u t) v ≤ C * bracket v ^ k := by
  obtain ⟨P,_,hp⟩ := density_bounds m hA
  obtain ⟨C,hC,hc⟩ := higher_logarithmic_estimates_of_upper_trace a
    (tensorBound m P + 1) m hm hA
  refine ⟨C,hC,?_⟩
  intro u σ hi h hs hb hj h₀ ht
  have hd := hp (u 0) hi.pos hj (.of_tensor h₀)
  exact hc u σ hi h hs hb hj h₀ (.of_continuous ht fun v =>
    (hd.scaled_le (u := u) (t := 0) hi.pos v).trans_lt (lt_add_one _))

/-- Joint regularity of order m through time zero supplies both the initial
jets and the scalar trace. -/
theorem higher_logarithmic_estimates_of_smooth_closed (a : InitialBounds)
    {A : ℝ} (m : ℕ) (hm : 0 < m) (hA : 0 ≤ A) :
    ∃ C > (0:ℝ), ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      ContDiffOn ℝ m (Function.uncurry u) (Ici 0 ×ˢ univ) →
      (∀ k, 0 < k → k ≤ m → ∀ v, logDerivativeNorm k (u 0) v ≤ A * bracket v ^ k) →
      ∀ t, 0 ≤ t → ∀ k, 0 < k → k ≤ m → ∀ v,
        logDerivativeNorm k (u t) v ≤ C * bracket v ^ k := by
  obtain ⟨C,hC,hc⟩ := higher_logarithmic_estimates_of_top_trace a m hm hA
  refine ⟨C,hC,?_⟩
  intro u σ hi h hs hb hu h₀
  have hp := (h.upper_trace hi hs hb).pos
  have hl : ContDiffOn ℝ m (Function.uncurry fun t => logDensity (u t)) (Ici 0 ×ˢ univ) :=
    hu.log fun z hz => (hp _ hz.1 z.2).ne'
  exact hc u σ hi h hs hb (.of_smooth_closed hl) h₀ (.of_smooth_closed hu hp)

end FengWangKac
