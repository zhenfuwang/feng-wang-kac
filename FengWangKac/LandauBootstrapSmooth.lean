import FengWangKac.LandauBootstrapDifferential

/-! # From the derivative hierarchy to full space-time smoothness -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Bootstrap

open Cut
variable {U : Set ℝ} {F : ℝ → Velocity → ℝ}

theorem Tower.joint (h : Tower m₀ U n u) (ho : IsOpen U) :
    ContDiffOn ℝ n (Function.uncurry u) (U ×ˢ univ) := by
  induction n generalizing u with
  | zero => simpa using h.base.spatial.continuous
  | succ n ih =>
    have hl := h.down
    obtain ⟨hu,b,hb,hb'⟩ := h
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      (ho.prod isOpen_univ).uniqueDiffOn]
    refine ⟨by simp,differential u b,?_,fun z hz =>
      (hb.derivative ho hu.spatial hb'.base.spatial hz.1 z.2).hasFDerivWithinAt⟩
    unfold differential
    refine ContDiffOn.add ((ih hb').smul contDiffOn_const) ?_
    exact ContDiffOn.sum fun i _ => (ih (hl.tail ho [i])).smul contDiffOn_const

theorem Layer.smooth (h : Layer 2 U u) (ho : IsOpen U)
    (he : Rate U u (fun t => operator (u t))) :
    ContDiffOn ℝ ∞ (Function.uncurry u) (U ×ˢ univ) :=
  contDiffOn_infty.mpr fun n => (h.tower ho he n).joint ho

theorem interior (Z : Extraction a B T f) (hs : 0 < s) :
    ContDiffOn ℝ ∞ (Function.uncurry Z.u) (Ioo s Z.τ ×ˢ univ) :=
  (layer Z hs).smooth isOpen_Ioo fun _ ht => Z.equation ⟨hs.trans ht.1,ht.2⟩

end Bootstrap

end Landau

end FengWangKac
