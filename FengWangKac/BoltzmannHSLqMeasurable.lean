import FengWangKac.BoltzmannHSLqIntegrated

/-! # Measurability of the physical Fisher costs -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}




theorem point_score_meas (hu : Measurable (Function.uncurry u)) :
    Measurable (fun z : ℝ × Velocity => weakScore (u z.1) (canonical (u z.1)) z.2) := by
  unfold weakScore
  exact hu.sqrt.inv.smul (canonical_meas hu)

private theorem after_meas : Measurable after := by
  have he : after = before ∘ reversal := funext fun x => (before_reverse x).symm
  rw [he]
  exact measurable_fst.comp reversal.measurable

theorem direct_pair {Z : ℝ × Velocity → Velocity} (hZ : Measurable Z)
    (P : Event → Pair) (hP : Measurable P) :
    Measurable (fun z : ℝ × Event => Z (z.1,(P z.2).1) + Z (z.1,(P z.2).2)) :=
  (hZ.comp (measurable_fst.prodMk ((hP.comp measurable_snd).fst))).add
    (hZ.comp (measurable_fst.prodMk ((hP.comp measurable_snd).snd)))

theorem parallel_meas (hu : Measurable (Function.uncurry u))
    (P : Event → Pair) (hP : Measurable P) :
    Measurable (fun z : ℝ × Event => parallelScore (u z.1) (canonical (u z.1)) (P z.2)) := by
  unfold parallelScore
  exact direct_pair (point_score_meas hu) P hP

theorem root_meas (b : Angular) (γ : ℝ) (hu : Measurable (Function.uncurry u)) :
    Measurable (fun z : ℝ × Event => rootRate b γ (u z.1) z.2) := by
  have hm (P : Event → Pair) (hP : Measurable P) :
      Measurable (fun z : ℝ × Event => product (u z.1) (u z.1) (P z.2)) :=
    (hu.comp (measurable_fst.prodMk ((hP.comp measurable_snd).fst))).mul
      (hu.comp (measurable_fst.prodMk ((hP.comp measurable_snd).snd)))
  exact (((full b γ).measurable.comp measurable_snd).mul
    (((hm before measurable_fst).add (hm after after_meas)).div_const 4)).sqrt

theorem center_meas (b : Angular) (γ : ℝ) (hu : Measurable (Function.uncurry u)) :
    Measurable (fun t => center b γ (u t) (canonical (u t))) := by
  haveI : SFinite events := Measure.prod.instSFinite (μ := (volume : Measure Pair))
    (ν := surface)
  have hj : Measurable (fun z : ℝ × Event => jump (u z.1) (canonical (u z.1)) z.2) :=
    (parallel_meas hu before measurable_fst).sub (parallel_meas hu after after_meas)
  have hm := ((((root_meas b γ hu).smul hj).norm.pow_const (2:ℕ)).ennreal_ofReal)
  exact hm.lintegral_prod_right' (ν := events)

theorem information_meas (hu : Measurable (Function.uncurry u)) :
    Measurable (fun t => squareIntegral volume (canonical (u t))) :=
  (((canonical_meas hu).norm.pow_const (2:ℕ)).ennreal_ofReal).lintegral_prod_right'

end Continuation.Viscosity
end FengWangKac.Boltzmann
