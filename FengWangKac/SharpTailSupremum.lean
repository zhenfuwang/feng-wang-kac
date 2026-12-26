import FengWangKac.SharpTailOriginal
import FengWangKac.SharpSmoothRadius

/-!
# The three bounds in the global power proposition

Use the same exponent for the two density ratios and for the power
dissipation. The bound is uniform over the smoothing exponent.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.Sharp

variable {N : ℕ} {T p M η : ℝ} {P F G : ℝ → Configuration N → ℝ}
  {u : ℝ → Velocity → ℝ} {A : ℝ → Configuration N → Configuration N}

def supPower (P G : ℝ → Configuration N → ℝ) (T p : ℝ) :=
  sSup ((fun t => ∫ V, powerDensity (P t) (G t) p V) '' Icc 0 T)

theorem GlobalPowerEstimate.supremum (h : GlobalPowerEstimate P G A T p M) (hT : 0 ≤ T) :
    supPower P G T p ≤ M := by
  refine csSup_le ((nonempty_Icc.mpr hT).image _) ?_
  rintro _ ⟨t,ht,rfl⟩
  exact (h.moments t ht).2

theorem AllPowers.power_bound (h : AllPowers u T p M) (hT : 0 ≤ T)
    (hn : 0 < N) (hη : 0 ≤ η) (hF : IsWeakKacSolution F)
    (h₀ : F 0 =ᵐ[volume] tensorDensity (u 0)) (hP : IsWeakKacSolution P)
    (h₁ : P 0 =ᵐ[volume] tensorDensity (smooth (smoothingRadius N η) (u 0))) :
    let ρ := fun t => smooth (smoothingRadius N η) (u t)
    let G := fun t => tensorDensity (N := N) (ρ t)
    let R := fun t => tensorDensity (N := N) (u t)
    ∃ A : ℝ → Configuration N → Configuration N, (∀ᵐ t ∂volume.restrict (Ioc 0 T), HasWeakScore (P t) (A t)) ∧
      GlobalPowerEstimate P G (fun t => shiftScore (ρ t) (A t)) T p M ∧
      (∀ t ∈ Icc 0 T, Integrable (powerDensity (F t) (R t) p)) ∧
      supPower P G T p +
        (∫ s in (0:ℝ)..T, ∫ V, powerLossDensity (P s) (G s) (shiftScore (ρ s) (A s)) p V) +
        supPower F R T p ≤ 3 * M := by
  intro ρ G R
  obtain ⟨B,_,_,hb⟩ := (h hn F hF).1 h₀
  obtain ⟨A,ha,_,he⟩ := (h hn P hP).2 _ (smoothingRadius_pos hn η)
    (smoothingRadius_le_one hn hη) (smoothingRadius_budget hn hη) h₁
  exact ⟨A,ha,he,fun t ht => (hb.moments t ht).1,
    (add_le_add (add_le_add (he.supremum hT) he.loss) (hb.supremum hT)).trans_eq (by ring)⟩

end FengWangKac.Sharp
