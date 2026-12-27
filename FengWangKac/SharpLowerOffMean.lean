import FengWangKac.SharpLowerGenerator

/-! # Expectation and absolute first moment of the additive generator -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}
variable {d c : ℝ} {P : ℝ → Configuration n → ℝ} {t T : ℝ} {u : ℝ → Velocity → ℝ}
variable {U H : ℝ}
variable {Y₂ Z₂ : Configuration 2 → ℝ} {K : Velocity × Velocity → ℝ}
  {i j : Fin n} {J : ℝ}
variable {b : InitialBounds} {σ : ℝ → Velocity → DiffusionFrame}
open First
variable {H₁ H₂ : Velocity × Velocity → ℝ}
variable {φ ψ : Velocity → ℝ}
variable {v w : Velocity}

def pairValue (hn : 2 ≤ n) (F : Configuration n → ℝ) (K : Velocity × Velocity → ℝ) :=
  ∫ V, marginalDensity hn F V * two K V

def pairMean (f : Velocity → ℝ) (K : Velocity × Velocity → ℝ) :=
  ∫ V, tensorDensity f V * two K V

theorem Bounds.off_mean (h : Bounds l L D p M F f) (hn : 2 ≤ n) (hk : Measurable K)
    (hi : Integrable (fun V => marginalDensity hn F V * two K V)) :
    Integrable (fun V => F V * offTest K V) ∧
      (∫ V, F V * offTest K V) = ((n:ℝ)-1) * pairValue hn F K := by
  have hn' := zero_lt_two.trans_le hn
  let X := fun (i j : Fin n) V => F V * K (V i,V j)
  have hj (i j : Fin n) (hij : j ∈ Finset.univ.erase i) : Integrable (X i j) :=
    (h.pair_test hn (Finset.mem_erase.mp hij).1.symm hk).1.mpr hi
  have hu (i : Fin n) :
      (∫ V, ∑ j ∈ Finset.univ.erase i, X i j V) = ((n:ℝ)-1) * pairValue hn F K := by
    rw [integral_finset_sum _ (hj i)]
    refine (Finset.sum_congr rfl (g := fun _ => pairValue hn F K)
      (fun j hij => (h.pair_test hn (Finset.mem_erase.mp hij).1.symm hk).2)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_fin,Nat.cast_sub hn',Nat.cast_one]
  have he : (fun V => F V * offTest K V) =
      fun V => (∑ i, ∑ j ∈ Finset.univ.erase i, X i j V) / n := by
    ext V
    simp only [offTest,offDiagonal,← mul_div_assoc,Finset.mul_sum,X]
  rw [he]
  refine ⟨(integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (hj i))).div_const _,?_⟩
  rw [integral_div,integral_finset_sum _ (fun i _ => integrable_finset_sum _ (hj i))]
  simp_rw [hu]
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn').ne']

theorem Bounds.pair_bound (h : Bounds l L D p M F f) (hn : 2 ≤ n)
    (hh : PairHardy F J) (hk : SingularTest C K) :
    Integrable (fun V => marginalDensity hn F V * two K V) ∧
    |pairValue hn F K| ≤ 1 + C^2 * J := by
  obtain ⟨hi,hb⟩ := h.marginal_hardy hn hh
  have hp := h.rate.pair (by decide : 0 < 2) hn
  obtain ⟨hj,hj'⟩ := hk.square hp.nonneg hp.integrable_left hi
  have hu := first_of_square hp.integrable_left hp.nonneg (two_meas hk.1) hj
  refine ⟨hu,abs_integral_le_integral_abs.trans ((integral_mono_ae hu.abs
    (hp.integrable_left.add'' hj) ?_).trans ?_)⟩
  · filter_upwards [hp.nonneg] with V hv
    rw [abs_mul,abs_of_nonneg hv,← mul_one_add]
    apply mul_le_mul_of_nonneg_left _ hv
    nlinarith only [sq_abs (two K V),sq_nonneg (|two K V| - 1)]
  rw [integral_add hp.integrable_left hj,hp.mass]
  exact add_le_add le_rfl (hj'.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _)))

theorem off_abs_le (K : Velocity × Velocity → ℝ) (V : Configuration n) :
    |offTest K V| ≤ offTest (fun z => |K z|) V := by
  rw [offTest,offTest,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    Finset.abs_sum_le_sum_abs _ _)

end FengWangKac.Sharp.Lower
