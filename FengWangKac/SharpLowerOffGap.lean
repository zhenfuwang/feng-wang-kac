import FengWangKac.SharpLowerOffDiagonal

/-! # Identifying the ordered pair sum and testing it against total entropy -/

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

theorem Bounds.label_gap (h : Bounds l L D p M F f) (hn : 2 ≤ n) (hk : Test K)
    (hij : i ≠ j) :
    gap F (tensorDensity f) (fun V => K (V i,V j)) = pairGap hn F f K := by
  let hf := h.profile.toPositiveDensity
  let μ := (hf.law : Measure Velocity)
  have hi := (hk.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).integrable_mul
    h.law.pair.integrable_left
  have hj := (hk.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).integrable_mul
    h.law.pair.integrable_right
  obtain ⟨he,he'⟩ := h.pair_test hn hij hk.meas
  have ht := product_test hf (pair_projection μ hij) hk.meas
  have hs := product_test hf (pair_projection μ (by decide : (0 : Fin 2) ≠ 1)) hk.meas
  have hx : (∫ V, tensorDensity f V * K (V i,V j)) =
      ∫ V, tensorDensity f V * two K V := ht.2.trans hs.2.symm
  rw [pairGap,gap_eq hi hj,gap_eq (he.mp hi) (hs.1.mpr (ht.1.mp hj)),he',hx]

theorem Bounds.off_gap (h : Bounds l L D p M F f) (hn : 2 ≤ n) (hk : Test K) :
    gap F (tensorDensity f) (offTest K) = ((n:ℝ)-1) * pairGap hn F f K := by
  let R := fun V => F V - tensorDensity f V
  let X := fun (i j : Fin n) V => R V * K (V i,V j)
  have hi (i j : Fin n) : Integrable (X i j) :=
    (hk.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).integrable_mul
      (h.law.pair.integrable_left.sub h.law.pair.integrable_right)
  have hn' := zero_lt_two.trans_le hn
  have he (i : Fin n) :
      (∫ V, ∑ j ∈ Finset.univ.erase i, X i j V) = ((n:ℝ)-1) * pairGap hn F f K := by
    rw [integral_finset_sum _ (fun j _ => hi i j)]
    refine (Finset.sum_congr rfl (g := fun _ => pairGap hn F f K)
      (fun j hj => h.label_gap hn hk (Finset.mem_erase.mp hj).1.symm)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_fin,Nat.cast_sub hn',Nat.cast_one]
  change (∫ V, R V * (offDiagonal K V / n)) = _
  simp_rw [← mul_div_assoc,offDiagonal,Finset.mul_sum]
  rw [integral_div,integral_finset_sum _ (fun i _ =>
    integrable_finset_sum _ (fun j _ => hi i j))]
  change (∑ i, ∫ V, ∑ j ∈ Finset.univ.erase i, X i j V) / (n:ℝ) = _
  simp_rw [he]
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn').ne']

theorem Bounds.center_bound (h : Bounds l L D p M F f) (hn : 2 ≤ n)
    (hp : 1 < p) (hr : 2 ≤ r) (hr' : p⁻¹ + (r:ℝ)⁻¹ ≤ 1)
    (hk : Test K) (hs : ∀ x y, K (x,y) = K (y,x))
    (hz : ∀ x, (∫ y, K (x,y) ∂(h.profile.toPositiveDensity.law : Measure Velocity)) = 0)
    (hB : 1 ≤ B) (hb : ∀ z, K z ^ 2 ≤ B) :
    |((n:ℝ)-1) * pairGap hn F f K| ≤
      √(2 * totalEntropy F (tensorDensity f)) * √((M+2) * (1 + offScale r B)) := by
  have hm := off_moment (h.profile.toPositiveDensity.law : Measure Velocity)
    (zero_lt_two.trans_le hn) hr hk hs hz hB hb
  obtain ⟨hi,hj⟩ := sum_moment h.profile.toPositiveDensity h.law.pair hp
    (zero_lt_two.trans_le hr) hr' h.power h.cost hm
  rw [← h.off_gap hn hk]
  exact test_bound h.law.pair ((offDiagonal_test hk).meas.div_const _).aemeasurable hi le_rfl hj

end FengWangKac.Sharp.Lower
