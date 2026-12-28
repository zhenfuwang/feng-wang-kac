import FengWangKac.LandauCutSphere

/-! # Scale invariant bounds of arbitrary order for the smoothed kernels -/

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

theorem kernel_order (p q : Velocity) (I : Word) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε > (0:ℝ), ∀ z, ‖z‖^(I.length+1) * |partialD I (kernel ε p q) z| ≤ K := by
  obtain ⟨M,hM⟩ := compact_sphereSet.exists_bound_of_continuousOn (kernel_sphere p q I)
  refine ⟨max 1 M,by positivity,?_⟩
  intro ε he z
  have h := hM _ (sphere_normalize he z)
  dsimp only at h
  have hr := radius_pos he z
  rw [Real.norm_eq_abs,← kernel_word_scale he hr,smul_inv_smul₀ hr.ne',abs_mul,
    abs_of_pos (pow_pos hr _)] at h
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (radius_le ε z) _)
    (abs_nonneg _)).trans (h.trans (le_max_right _ _))

theorem finite_majorant {α : Type*} [Fintype α] (k : α → ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ i, k i ≤ K := by
  refine ⟨(∑ i, |k i|) + 1,by positivity,?_⟩
  intro i
  exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |k i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one))

theorem kernel_uniform (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε > (0:ℝ), ∀ i j : Fin 3, ∀ I : Word, I.length ≤ n → ∀ z,
      ‖z‖^(I.length+1) * |partialD I (kernel ε (basis i) (basis j)) z| ≤ K := by
  let J := Fin 3 × Fin 3 × Index n
  choose k _ hk using fun a : J => kernel_order (basis a.1) (basis a.2.1) a.2.2.val
  obtain ⟨K,hK,h⟩ := finite_majorant k
  refine ⟨K,hK,?_⟩
  intro ε he i j I hi z
  exact (hk (i,j,⟨I,hi⟩) ε he z).trans (h _)

end Cut

end Landau

end FengWangKac
