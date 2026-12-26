import FengWangKac.SharpLocalData
import FengWangKac.SharpLocalExponent
import FengWangKac.SharpLocalReduction
import FengWangKac.SharpLabels

/-!
# Pair information and the static local entropy bound

The pair estimate holds for every exchangeable density of finite relative
entropy with an integrable p-th likelihood power. Its constant is chosen
before the reference density or the particle count.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp
open Rosenthal

theorem pair_bound {p : ℝ} (hp : 1 < p) :
    ∃ C > (0 : ℝ), ∀ f, PositiveDensity f → PairBound f p C := by
  obtain ⟨n,hn,u,hc,hu,hs⟩ := even_exponent hp
  let c := Pair.pairCoefficient (↑(2*n):ℝ)⁻¹
  have hpos : 0 < c := Pair.pairCoefficient_pos _
  have hpu := zero_lt_one.trans hu
  have hM : 0 < momentFactor p u := by
    have h₀ := sub_pos.mpr hs
    unfold momentFactor logFactor
    positivity
  have hL := zero_lt_one.trans_le (labelScale_ge n)
  refine ⟨c * labelScale n ^ 4 * momentFactor p u ^ 4,by positivity,?_⟩
  intro f hf m hm F hx hF hi
  obtain ⟨hr,ir,mr,er,he⟩ := ratio_properties hF hf
  obtain ⟨ip,ep⟩ := ratio_power hf hi
  obtain ⟨A,hl,hA⟩ := likelihood_budget hr ir mr hp hu hs ip
  obtain ⟨a,b,ht,ma,mb,na,nb,hb,ea,eb,e₁,e₂⟩ := label_tests hx hF hf hm
  have h : TwoLabels (hf.law : Measure Velocity) (labelRatio F f) a b :=
    ⟨ht,hm,ma,mb,na,nb,hb,ea,eb⟩
  have hd : m * (∫ x, a x * log (a x) ∂(hf.law : Measure Velocity)) ≤ A := by
    have hm' : 1 ≤ m := by omega
    rw [e₁,blockD_eq hm']
    exact (hx.one_block hF hf hm').trans (he ▸ hl.entropy_bound hc er)
  have d := h.data hl hc hn hd
  have hv := h.pair_info.2
  rw [e₂,e₁] at hv
  rw [ep] at hA
  unfold pairExcess
  rw [← hv]
  refine d.bound.trans ?_
  rw [mul_pow,← mul_assoc]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hA (show 0 ≤ c * labelScale n ^ 4 by positivity))
    (sq_nonneg (m:ℝ))).trans_eq ?_
  ring

theorem local_entropy {p M : ℝ} (hp : 1 < p) (hM : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ {N : ℕ} (F : Configuration N → ℝ) f, PositiveDensity f →
      ExchangeableDensity F → EntropyPair F (tensorDensity f) →
      Integrable (powerDensity F (tensorDensity f) p) →
      (∫ V, powerDensity F (tensorDensity f) p V) ≤ M →
      ∀ k, 0 < k → k ≤ N →
        0 ≤ blockD F f k - k * blockD F f 1 ∧
        blockD F f k - k * blockD F f 1 ≤ C * k * ((k:ℝ) - 1) / (N:ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := pair_bound hp
  have h₀ := sub_pos.mpr hp
  refine ⟨localConstant p C M,by unfold localConstant; positivity,?_⟩
  intro N F f hf hx hF hi hm k hk hkn
  exact local_of_pair hx hF hf hp hC.le hM hi hm (h f hf) hk hkn

end FengWangKac.Sharp
