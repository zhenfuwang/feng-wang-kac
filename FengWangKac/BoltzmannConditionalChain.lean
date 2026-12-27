import FengWangKac.BoltzmannHalfChain
import FengWangKac.SharpLocalReduction

/-! # Averaged conditional pair and one-particle entropy bounds -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}

def splitAt (hj : j ≤ n) : Fin j ⊕ Fin (n-j) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hj))

def remainderLaw (hj : j ≤ n) (F : Configuration n → ℝ) (x : Configuration j) :=
  conditional (F ∘ joinBlocks (splitAt hj)) x

def conditionalMean (F : Configuration n → ℝ)
    (A : ∀ r, (Configuration r → ℝ) → ℝ) (j : ℕ) :=
  if hj : j ≤ n then
    ∫ x, marginalDensity hj F x * A (n-j) (remainderLaw hj F x)
  else 0

def averaged (F : Configuration n → ℝ) (A : ∀ r, (Configuration r → ℝ) → ℝ) :=
  halfMean n (conditionalMean F A)

theorem conditional_block (he : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (hj : j ≤ n) (hk : j+k ≤ n) :
    Integrable (fun x => marginalDensity hj F x * blockD (remainderLaw hj F x) f k) ∧
      conditionalMean F (fun _ Q => blockD Q f k) j = blockD F f (j+k) - blockD F f j := by
  rw [conditionalMean,dif_pos hj]
  exact block_increment he hF hf (splitAt hj) (by omega : k ≤ n-j)

theorem conditional_excess (he : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (hj : j ≤ n) (hk : j+2 ≤ n) :
    Integrable (fun x => marginalDensity hj F x * pairExcess (remainderLaw hj F x) f) ∧
      conditionalMean F (fun _ Q => pairExcess Q f) j =
        blockD F f (j+2) - 2 * blockD F f (j+1) + blockD F f j := by
  rw [conditionalMean,dif_pos hj]
  exact block_second he hF hf (splitAt hj) (by omega : 2 ≤ n-j)

theorem conditional_law (he : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (hj : j ≤ n) :
    ∀ᵐ x ∂volume, 0 ≤ marginalDensity hj F x ∧
      ExchangeableDensity (remainderLaw hj F x) ∧ (0 < marginalDensity hj F x →
        EntropyPair (remainderLaw hj F x) (tensorDensity f)) := by
  have hJ := hF.split hf (splitAt hj)
  filter_upwards [hJ.left_pair.nonneg,he.conditional_exchangeable (splitAt hj),hJ.chain_rule]
    with x hx hs hc
  exact ⟨hx,hs,hc.1⟩

theorem convex_blocks (he : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (hn : 2 ≤ n) :
    ConvexChain (blockD F f) n (normalizedEntropy F (tensorDensity f)) := by
  have hn' : 0 < n := by omega
  have ht := totalEntropy_eq hn' F (tensorDensity f)
  refine ⟨?_,?_,fun _ h => blockD_nonneg hF hf h,
    (blockD_le_full he hF hf le_rfl).trans_eq ht,?_⟩
  · have hp := hF.totalEntropy_nonneg
    rw [ht] at hp
    exact nonneg_of_mul_nonneg_right hp (by positivity : 0 < (n:ℝ))
  · rw [blockStep,blockD_zero hF hf,sub_zero]
    exact blockD_nonneg hF hf (by omega)
  intro j hj
  have hj' : j ≤ n := by omega
  rw [← (conditional_excess he hF hf hj' hj).2,conditionalMean,dif_pos hj']
  apply integral_nonneg_of_ae
  filter_upwards [conditional_law he hF hf hj'] with x hx
  rcases hx.1.eq_or_lt with hz|hp
  · rw [← hz,zero_mul]
    exact le_rfl
  have hh := blockD_lower hx.2.1 (hx.2.2 hp) hf (by decide : 0 < 2) (by omega)
  push_cast at hh
  exact mul_nonneg hp.le (sub_nonneg.mpr hh)

theorem halfMean_congr {g h : ℕ → ℝ} (he : ∀ j, j < n/2 → g j = h j) :
    halfMean n g = halfMean n h :=
  congrArg (((n/2 : ℕ):ℝ)⁻¹ * ·)
    (Finset.sum_congr rfl (fun j hj => he j (Finset.mem_range.mp hj)))

theorem entropy_chain (he : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (hn : 2 ≤ n) :
    let H := normalizedEntropy F (tensorDensity f)
    averaged F (fun _ Q => pairExcess Q f) ≤ 6 * H / n ∧
    averaged F (fun _ Q => blockD Q f 2) ≤ 4 * H ∧
    averaged F (fun _ Q => blockD Q f 1) ≤ 2 * H := by
  have h := convex_blocks he hF hf hn
  refine ⟨le_trans (le_of_eq ?_) (h.information hn),le_trans (le_of_eq ?_) (h.pair hn),
    le_trans (le_of_eq ?_) (h.single hn)⟩
  · exact halfMean_congr fun j hj =>
      (conditional_excess he hF hf (j := j) (by omega) (by omega)).2
  · exact halfMean_congr fun j hj =>
      (conditional_block he hF hf (j := j) (k := 2) (by omega) (by omega)).2
  exact halfMean_congr fun j hj =>
    (conditional_block he hF hf (j := j) (k := 1) (by omega) (by omega)).2

end FengWangKac.Boltzmann
