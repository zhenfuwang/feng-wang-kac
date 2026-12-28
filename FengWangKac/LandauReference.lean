import FengWangKac.LandauGlobalSolution
import FengWangKac.OriginalPaper

/-! # The Landau reference trajectory as a function of the initial density -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The comparison class only requires the original equation, mass and
local Fisher control in addition to joint regularity. -/
structure Reference (f : Velocity → ℝ) (u : ℝ → Velocity → ℝ) : Prop where
  initial : u 0 = f
  solution : IsLandauSolution u
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)
  mass : ∀ t, 0 ≤ t → (∫ v, u t v) = 1
  fisher : LocallyBoundedFisher u

theorem Reference.density (h : Reference f u) (hi : InitialDensity a f) :
    InitialDensity a (u 0) := by rwa [h.initial]

theorem Reference.norms (h : Reference f u) (hi : InitialDensity a f) :
    LocallyBoundedLandau u :=
  h.solution.exists_frame.choose_spec.local_norms_of_mass_fisher
    (h.density hi) h.smooth (fun t ht => h.mass t ht.le) h.fisher

theorem Reference.unique (h : Reference f u) (hi : InitialDensity a f) (hg : Reference f b) :
    EqOn u b (Ici 0) :=
  h.solution.eqOn_of_local_norms hg.solution (h.density hi) h.smooth hg.smooth
    (h.norms hi) (hg.norms hi) (EventuallyEq.of_eq (h.initial.trans hg.initial.symm))

def flow (hi : InitialDensity a f) := (exists_complete hi).choose

theorem flow_initial (hi : InitialDensity a f) : flow hi 0 = f :=
  (exists_complete hi).choose_spec.1

theorem flow_complete (hi : InitialDensity a f) : Complete (flow hi) :=
  (exists_complete hi).choose_spec.2

theorem reference (hi : InitialDensity a f) : Reference f (flow hi) := by
  have h := flow_complete hi
  have hi' : InitialDensity a (flow hi 0) := by rwa [flow_initial]
  obtain ⟨hm,hI⟩ := h.mass_fisher hi'
  exact ⟨flow_initial hi,h.trajectory,h.smooth,hm,hI⟩

theorem flow_unique (hi : InitialDensity a f) (h : Reference f b) :
    EqOn (flow hi) b (Ici 0) := (reference hi).unique hi h

end Landau

end FengWangKac
