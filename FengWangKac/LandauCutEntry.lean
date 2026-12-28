import FengWangKac.LandauCutTransfer

/-! # The regularized diffusion entries and their exact spatial derivatives -/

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
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

def entry (ε : ℝ) (f : Velocity → ℝ) (i j : Fin 3) :=
  convolve (kernel ε (basis i) (basis j)) f

def matrix (ε R : ℝ) (f : Velocity → ℝ) : Entries :=
  fun i j x => bernsteinCutoff R x ^ 2 * entry ε f i j x

def source (R : ℝ) (x : Velocity) := 8*π*bernsteinCutoff R x^2

theorem entry_apply (ε : ℝ) (f : Velocity → ℝ) (i j : Fin 3) (x : Velocity) :
    entry ε f i j x = bilinear ε f x (basis i) (basis j) := rfl

theorem rhs_eq (ε R : ℝ) (f : Velocity → ℝ) :
    rhs ε R f = fun x => contract (matrix ε R f) f x + reaction (source R) f x := by
  funext x
  rw [rhs,mul_add,contraction,contract,reaction,source]
  simp only [matrix,entry_apply,cons,nil,Finset.mul_sum,mul_assoc]
  ring

theorem entry_smooth (he : 0 < ε) (hr : 0 < R) (hs : Supported f R) (hf : Continuous f)
    (i j : Fin 3) : ContDiff ℝ ∞ (entry ε f i j) :=
  convolve_smooth hr hs hf (kernel_smooth he _ _)

theorem Solution.entry_joint (hu : Solution ε R B T f u τ) (i j : Fin 3) (I : Word) :
    ContinuousOn (fun z : ℝ × Velocity => partialD I (entry ε (u z.1) i j) z.2)
      (Icc 0 τ ×ˢ univ) := by
  have hs (t) (ht : t ∈ Icc 0 τ) := (hu.data _ ht).support
  have hg := kernel_smooth hu.core (basis i) (basis j)
  refine (convolve_joint hs hu.continuous (HigherBernstein.smooth hg I).continuous).congr ?_
  intro z hz
  have hr := hu.radius
  exact congrFun (convolve_word (by positivity) (hs _ hz.1) (hu.smooth hz.1).continuous hg I) _

theorem entry_derivative (he : 0 < ε) (hr : 0 < R) (hs : Supported f R)
    (hf : ContDiff ℝ ∞ f) (i j k : Fin 3) (I : Word) :
    partialD (k::I) (entry ε f i j) =
      convolve (D (basis k) (kernel ε (basis i) (basis j))) (partialD I f) :=
  transfer_except_one hr hs hf (kernel_smooth he _ _) _ _

end Cut

end Landau

end FengWangKac
