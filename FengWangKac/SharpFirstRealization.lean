import FengWangKac.SharpFirstCore
import FengWangKac.SharpFirstSmoothed
import FengWangKac.SharpCommonRegular
import FengWangKac.SharpTailRefined

/-!
# Simultaneous realization of the first-marginal evolution and power bound

The score is chosen by the power theorem. Uniqueness of weak scores
then transfers absolute dissipation integrability to the same field.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff
namespace FengWangKac.Sharp.First

variable {n : ℕ} {P : ℝ → Configuration n → ℝ} {u : ℝ → Velocity → ℝ}
  {l L G H h T p M : ℝ}

theorem realization (hn : 1 ≤ n) (ht : 0 ≤ T) (d : Reference l L G H u)
    (hc : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ))
    (ha : AllPowers u T p M) (hh : 0 < h) (hh' : h ≤ 1) (hr : (n:ℝ) * h^2 ≤ 1)
    (hw : IsWeakKacSolution P) (h₀ : P 0 =ᵐ[volume] tensorDensity (smooth h (u 0))) :
    ∃ A g, Evolution hn P A g (fun t => smooth h (u t)) (refFlux h u) T ∧
      GlobalPowerEstimate P (fun t => tensorDensity (smooth h (u t)))
        (fun t => shiftScore (smooth h (u t)) (A t)) T p M := by
  obtain ⟨A,hs,he,hpow⟩ := (ha hn P hw).2 h hh hh' hr h₀
  have b := d.smoothed hh hh' 0 le_rfl
  let a : Common.Datum G H := ⟨u 0,d.diff 0 le_rfl,(d.profile 0 le_rfl).pos,
    d.flux 0 le_rfl,h,hh,hh'⟩
  obtain ⟨g,hg,_⟩ := a.first_regular b.lower b.upper b.profile hn hw h₀
  have hu (v : Velocity) : ContinuousOn (fun t => u t v) (Ici 0) :=
    hc.comp (continuous_id.prodMk (continuous_const (y := v))).continuousOn
      (fun _ h => ⟨h,mem_univ _⟩)
  refine ⟨A,g,⟨?_,h₀,?_,hg,fun t h => (d.smoothed hh hh' t h).profile.toPositiveDensity,
    smoothed_spatial d hc hh 2,smoothed_flow d hu hh hh'⟩,hpow⟩
  · exact scoreLaw hn ht b.lower b.upper b.profile (b.regular.of_le (by simp)) b.flux hw h₀ hs he
  · intro t h
    have w := d.smoothed hh hh' t h
    exact transfer_law b.lower b.upper hn b.profile b.diff.continuous
      w.profile w.diff.continuous hw h₀ h

end FengWangKac.Sharp.First
