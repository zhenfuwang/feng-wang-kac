import FengWangKac.SharpLowerDiagonal

/-!
# Matching lower bounds simultaneously for all block sizes

The same small positive constant works at one label and for the
off-diagonal test at any larger number of labels.
-/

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

def Matching (b : ℝ) (F : Configuration n → ℝ) (f : Velocity → ℝ) : Prop :=
  ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
    b * ((k:ℝ)/n) ≤ (∫ V, |marginalDensity hkn F V - tensorDensity f V|) ∧
    b^2 / 2 * ((k:ℝ)/n)^2 ≤ totalEntropy (marginalDensity hkn F) (tensorDensity f)

def matchingConstant (A : Velocity →L[ℝ] Velocity) (l L D M a : ℝ) (r : ℕ) :=
  distanceConstant a D ((M+2) * blockCost A l L (r*2*2)^4)

theorem Bounds.matching (h : Bounds l L D p M F f) (hl : 0 < l) (hL : 0 < L)
    (hD : 0 ≤ D) (hp : 1 < p) (hr : 0 < r) (hr' : p⁻¹ + (r:ℝ)⁻¹ ≤ 1)
    (hn : 2 ≤ n) (hc : Covariances A F d c) (ha : 0 < a) {s : ℝ}
    (hd : d + ((n:ℝ)-1)*c = s) (hs : 4*a ≤ |s - sigma A f|)
    (hu : diagonalCost A l L D M r / n ≤ 2*a)
    (he : a / n ≤ |d - sigma A f|) :
    Matching (matchingConstant A l L D M a r) F f := by
  have hn' : 0 < n := by omega
  have ht := (h.diagonal_upper hl hL hD hp hr hr' hc hn').trans hu
  have hsep : 2*a ≤ |s-d| := by linarith only [ht,hs,abs_sub_le s d (sigma A f)]
  intro k hk hkn
  let i : Fin k := ⟨0,hk⟩
  have h₀ : 0 < (k:ℝ)/n := by positivity
  have h₁ := h.rate.pair hk hkn
  obtain ⟨hi,hb⟩ := h.marginal_power hp hkn
  have bound (X : Configuration k → ℝ) (hx : Measurable X)
      (hx' : ∀ V, |X V| ≤ |block A V| + |diagonal A i V|)
      (hg : a * ((k:ℝ)/n) ≤ |gap (marginalDensity hkn F) (tensorDensity f) X|) :
      matchingConstant A l L D M a r * ((k:ℝ)/n) ≤
        ∫ V, |marginalDensity hkn F V - tensorDensity f V| :=
    block_distance hl hL hp hr hr' h.profile h.centered h₁ hi hb A i hx hx' h₀ ha hD
      (h.rate.entropy hk hkn) hg
  suffices hb' : matchingConstant A l L D M a r * ((k:ℝ)/n) ≤
      ∫ V, |marginalDensity hkn F V - tensorDensity f V| from
    ⟨hb',entropy_of_distance h₀.le (distanceConstant_pos ha _ _) hk h₁ hb'⟩
  by_cases hke : k = 1
  · apply bound _ (continuous_diagonal A i).measurable (diagonal_le A i)
    rw [h.diagonal_gap hl hL hc hkn i,hke,Nat.cast_one,← mul_div_assoc,mul_one]
    exact he
  · apply bound _ (continuous_cross A i).measurable (cross_le A i)
    rw [h.cross_gap hl hL hc hkn i]
    exact many_gap hn (by omega) hd hsep

end FengWangKac.Sharp.Lower
