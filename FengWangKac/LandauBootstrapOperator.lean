import FengWangKac.LandauBootstrapPotentialTime

/-! # The Landau equation produces a hierarchy of every finite order -/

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

theorem Tower.evolution (h : Tower 2 U n u) (ho : IsOpen U) :
    Tower 2 U n (fun t => operator (u t)) := by
  have hd : Tower 2 U n (fun t => landauContraction (u t) (u t)) :=
    Tower.sum (b := fun i t x => ∑ j, potential (basis i) (basis j) (u t) x *
      partialD [i,j] (u t) x) fun i =>
      Tower.sum (b := fun j t x => potential (basis i) (basis j) (u t) x *
        partialD [i,j] (u t) x) fun j =>
          (h.coefficient ho _ _).mul (h.tail ho _)
  change Tower 2 U n (fun t x => landauContraction (u t) (u t) x + 8*π*u t x^2)
  simp only [sq]
  exact hd.add ((h.mul h).smul (8*π))

theorem Layer.tower (h : Layer 2 U u) (ho : IsOpen U)
    (he : Rate U u (fun t => operator (u t))) (n : ℕ) : Tower 2 U n u := by
  induction n with
  | zero => exact h
  | succ n ih => exact ⟨h,_,he,ih.evolution ho⟩

theorem layer (Z : Extraction a B T f) (hs : 0 < s) : Layer 2 (Ioo s Z.τ) Z.u where
  spatial := Z.spatial.mono fun _ ht => ⟨hs.trans ht.1,ht.2.le⟩
  bounds n := by
    obtain ⟨K,hK,hk⟩ := Z.smooth_decay n (by decide : 3 ≤ 3) hs
    exact ⟨K,hK,fun t ht => (hk t (Ioo_subset_Icc_self ht)).weaken le_rfl (by decide)⟩

end Bootstrap

end Landau

end FengWangKac
