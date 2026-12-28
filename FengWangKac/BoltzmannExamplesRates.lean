import FengWangKac.BoltzmannExamplesMixture
import FengWangKac.BoltzmannExamplesRadial
import FengWangKac.BoltzmannVerySoftInitialInverse
import FengWangKac.BoltzmannVerySoftTheorem

/-! # Particle estimates for the initial densities from the introduction -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Examples
open Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}

theorem Admissible.rates (hf : Admissible f)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) (hT : 0 < T) :
    ∃ τ ∈ Ioc 0 T, ∃ u c K s A M, u 0 = f ∧ LogSolution b γ u τ c K s A M ∧
      (∀ t ∈ Icc 0 τ, SameMoments (u t) f) ∧
      (∀ q : ℝ → Velocity → ℝ, q 0 = f → Interior b γ q τ → EqOn q u (Icc 0 τ)) ∧
      VerySoftRates b γ u τ K s A := by
  obtain ⟨_,_,_,h⟩ := hf
  obtain ⟨τ,ht,u,c,K,s,M,hu⟩ := very_soft_potentials h hb hγ hT
  exact ⟨τ,ht,u,c,K,s,_,M,hu⟩

theorem radial_inverse (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) (hT : 0 < T) :
    ∃ τ ∈ Ioc 0 T, ∃ u c K s M, u 0 = law radial ∧ s ∈ Ioo (3/4:ℝ) 1 ∧
      LogSolution b γ u τ c K s (3/2) M ∧
      (∀ t ∈ Icc 0 τ, SameMoments (u t) (law radial)) ∧
      (∀ q : ℝ → Velocity → ℝ, q 0 = law radial → Interior b γ q τ → EqOn q u (Icc 0 τ)) ∧
      ∃ R > 0, ∀ (n : ℕ) (hn : 2 ≤ n),
        let X := radial_data.slice.datum.solution hn hb.folded hγ.nonpos
        WeakMaster b γ (law radial) (partition radial)⁻¹ 1 (fun t => X t) ∧
          FiniteRate X u τ (R/n) := by
  have he := very_soft_initial_inverse radial_data radial_bounds hb hγ (by norm_num) hT
  rwa [show (3/2:ℝ)/2 = 3/4 by norm_num] at he

end Examples

end FengWangKac.Boltzmann
