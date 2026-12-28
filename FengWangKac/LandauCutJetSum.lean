import FengWangKac.LandauCutJetPairs

/-! # Counting the diffusion commutators and the reaction terms -/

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

theorem uniform_sum {F : ι → ℝ} (h : ∀ i, |F i| ≤ C) :
    |∑ i, F i| ≤ (Fintype.card ι : ℝ)*C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _ => h i)).trans_eq ?_)
  simp

theorem Coefficients.diffusion {H : Entries} (ha : Coefficients n C α H ψ x)
    (hc : 0 < c) (hm : 0 < M) (hC : 0 < C) (hα : 0 ≤ α) (hs : Coercive c x S)
    (hp : Prior n m₀ M f x) (hi : I.length = n) :
    |commutator H I f x| ≤ (9*2^n*C*(M+1+(√c)⁻¹))*jetSize n m₀ α S f x := by
  have hz := jetSize_pos n m₀ hα S f x
  have hl : ((splits I).length : ℝ) ≤ (2:ℝ)^n := by
    have hh := splits_length I
    rw [hi] at hh
    exact_mod_cast (show (splits I).length ≤ (2:ℕ)^n by omega)
  refine (uniform_sum (F := fun i => ∑ j, Ordered.terms (H i j) (partialD [i,j] f) (splits I) x)
    (fun i => uniform_sum (fun j => terms_bound (splits I)
      (f := H i j) (g := partialD [i,j] f)
      (fun _ hh => ha.pair hc hm hC hα hs hp i j hi hh)))).trans ?_
  rw [Fintype.card_fin]
  push_cast
  calc
    _ ≤ 3*(3*(2^n*(C*(M+1+(√c)⁻¹)*jetSize n m₀ α S f x))) := by gcongr
    _ = _ := by ring

def jetCost (n : ℕ) (M C c : ℝ) :=
  9*2^n*C*(M+1+(√c)⁻¹) + 2^n*C*(2^n*M*(M+1))

theorem Frame.jet_bound (hS : Frame ε f x S) (he : 0 < ε) (hr : 0 < R)
    (hf : Data (2*R) B f) (hc : 0 < c) (hm : 0 < M) (hC : 0 < C)
    (ha : Coefficients n C (bernsteinCutoff R x) (matrix ε R f) (source R) x)
    (hs : Coercive c x S) (hp : Prior n m₀ M f x) (hi : I.length = n) (hn : 0 < n) :
    |partialD I (rhs ε R f) x - bernsteinCutoff R x ^ 2 * frameLaplacian S (partialD I f) x| ≤
      jetCost n M C c * jetSize n m₀ (bernsteinCutoff R x) S f x := by
  have hα := (bernsteinCutoff_range R x).1
  rw [hS.remainder he hr hf,jetCost,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ha.diffusion hc hm hC hα hs hp hi)
    (hp.reaction hm hα hC hf.smooth (source_smooth R) ha.source S hi hn))

end Cut

end Landau

end FengWangKac
