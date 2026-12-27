import FengWangKac.SharpLowerCovariance

/-! # Counting diagonal and off-diagonal contributions to block momentum -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}

structure Covariances (A : Velocity →L[ℝ] Velocity) (F : Configuration n → ℝ)
    (d c : ℝ) : Prop where
  finite : FiniteEnergy F
  diag : ∀ i, cov A F i i = d
  off : ∀ i j, i ≠ j → cov A F i j = c

variable {d c : ℝ}

theorem covariances (h : FiniteEnergy F) (he : ExchangeableDensity F)
    (A : Velocity →L[ℝ] Velocity) {i j : Fin n} (hij : i ≠ j) :
    Covariances A F (cov A F i i) (cov A F i j) :=
  ⟨h,fun u => cov_diagonal_eq he A u i,fun _ _ huv => cov_distinct_eq he A huv hij⟩

theorem Covariances.row (h : Covariances A F d c)
    (e : Fin k ↪ Fin n) (i : Fin k) :
    (∑ j, cov A F (e i) (e j)) = d + ((k:ℝ)-1) * c := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),h.diag]
  congr 1
  calc
    _ = ∑ _j ∈ Finset.univ.erase i, c :=
      Finset.sum_congr rfl fun j hj => h.off _ _ (e.injective.ne (Finset.mem_erase.mp hj).1.symm)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub (Fin.pos i),Nat.cast_one]

theorem Covariances.block_mean (h : Covariances A F d c)
    (e : Fin k ↪ Fin n) (hk : 0 < k) :
    (∫ V, F V * block A (V ∘ e)) = d + ((k:ℝ)-1) * c := by
  rw [h.finite.block_cov]
  simp_rw [h.row e]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hk).ne']

theorem Covariances.cross_mean (h : Covariances A F d c)
    (e : Fin k ↪ Fin n) (i : Fin k) :
    Integrable (fun V => F V * cross A i (V ∘ e)) ∧
    (∫ V, F V * cross A i (V ∘ e)) = ((k:ℝ)-1) * c := by
  have hi := h.finite.block_integrable A e
  have hj : Integrable (fun V => F V * diagonal A i (V ∘ e)) :=
    h.finite.cov_integrable A (e i) (e i)
  have hd : (∫ V, F V * diagonal A i (V ∘ e)) = d := h.diag (e i)
  simp_rw [cross,mul_sub]
  exact ⟨hi.sub hj,by rw [integral_sub hi hj,h.block_mean e (Fin.pos i),hd,add_sub_cancel_left]⟩

end FengWangKac.Sharp.Lower
