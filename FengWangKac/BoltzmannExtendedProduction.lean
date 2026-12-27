import FengWangKac.BoltzmannExtendedLog

/-! # The signed production, including negative infinity -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {W : Rate} {hf : PositiveDensity f} {a A c C s L : ℝ}
variable {i l : Fin n}
open scoped ENNReal

def extendedProduction (W : Rate) (F : Configuration n → ℝ) (f : Velocity → ℝ)
    (k : Fin n) : EReal :=
  (normalization n : EReal) * (∑ i : Fin n, ∑ l : Fin n,
    if hi : i < l then extendedLog W F f hi.ne else 0) -
    (marginalMean F k (projection W f) : EReal)

private theorem cast_sum {α : Type*} (s : Finset α) (g : α → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, (g i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx,Finset.sum_insert hx,EReal.coe_add,ih]

theorem LogProduction.extended {k : Fin n} (hg : LogProduction W F f k) :
    extendedProduction W F f k = (production W F f k : EReal) := by
  unfold extendedProduction production pairs
  simp only [EReal.coe_sub,EReal.coe_mul,cast_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  split_ifs with hi
  · exact (hg.pair i l hi.ne).extended
  · exact EReal.coe_zero.symm

private theorem sum_bottom (g : Fin n → EReal) (hi : g i = ⊥) :
    ∑ j, g j = ⊥ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),hi,EReal.bot_add]

theorem production_bottom {k : Fin n} (hn : 2 ≤ n) (hi : i < l)
    (h : (W.particle hi.ne).loss F (tensorDensity f) = ∞) :
    extendedProduction W F f k = ⊥ := by
  let g := fun i l : Fin n => if hi : i < l then extendedLog W F f hi.ne else 0
  have hr : g i l = ⊥ := by rw [show g i l = _ from dif_pos hi,extendedLog_bot h]
  have he := sum_bottom (i := i) (fun r => ∑ j, g r j) (sum_bottom (g i) hr)
  rw [extendedProduction,he,EReal.coe_mul_bot_of_pos (normalization_pos hn),EReal.bot_sub]

theorem TwoGaussians.production_cases (h : TwoGaussians f c C a A)
    (he : ExchangeableDensity F) (hf : PositiveDensity f) (hF : EntropyPair F (tensorDensity f))
    (hn : 2 ≤ n) (hb : W.pair.Bounded L) {k : Fin n}
    (hi : Integrable (fun V => F V * projection W f (V k))) :
    extendedProduction W F f k = ⊥ ∨ LogProduction W F f k := by
  by_cases hg : ∀ i l : Fin n, ∀ h : i ≠ l, LogFinite W F f h
  · exact .inr ⟨hg,hi⟩
  push_neg at hg
  obtain ⟨i,l,hp,hg⟩ := hg
  rw [h.finite_iff_loss hf hF hb hp,not_not] at hg
  left
  rcases hp.lt_or_gt with hp|hp
  · exact production_bottom hn hp hg
  exact production_bottom hn hp ((loss_common W he hf hp.ne hp.ne').trans hg)

end FengWangKac.Boltzmann
