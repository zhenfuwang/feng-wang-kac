import FengWangKac.BoltzmannTiltUpdate

/-! # Deletion of a collision pair and its matching cost -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}

def remainder (Q : Pair → ℝ) (τ : ℝ) (i j : Fin n) (X : Configuration n) :=
  bulk Q τ (Finset.univ \ ends (i,j)) X

def correction (Q : Pair → ℝ) (τ : ℝ) (X : Configuration n) :=
  log (bulk Q τ Finset.univ X)

def expense (Q T : Pair → ℝ) (τ K : ℝ) (i j : Fin n) (X : Configuration n) :=
  2*(1+2*K)*(chance Q τ X i + chance Q τ X j) + T (extract i j X)

theorem bulk_congr (he : ∀ k ∈ I, X k = Y k) (Q : Pair → ℝ) (τ : ℝ) :
    bulk Q τ I X = bulk Q τ I Y := by
  refine sum_congr rfl fun M hM => prod_congr rfl fun e he' => ?_
  have hh := (mem_family.mp hM).inside e he'
  rw [edgeWeights,edgeWeights,he _ (hh (by simp [ends] : e.1 ∈ ends e)),
    he _ (hh (by simp [ends] : e.2 ∈ ends e))]

theorem remainder_collide (Q : Pair → ℝ) (τ : ℝ) (i j : Fin n)
    (X : Configuration n) (σ : Direction) :
    remainder Q τ i j (collide i j X σ) = remainder Q τ i j X := by
  refine bulk_congr (fun k hk => ?_) _ _
  have he := (Finset.mem_sdiff.mp hk).2
  simp [ends] at he
  exact collide_unaffected _ _ he.1 he.2

theorem factor_le (ht : τ ≤ 1/2) (n : ℕ) :
    factor n τ ≤ (n:ℝ)⁻¹ * 2 := by
  have hb := sub_pos.mpr (by linarith : τ < 1)
  rw [factor,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (pow_pos hb _)).mpr ?_) (by positivity)
  nlinarith only [ht,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (by linarith : (1:ℝ)/2 ≤ 1-τ) 2]

theorem row_exp (ht : τ ≤ 1/2) (hp : ∀ p, 0 ≤ Q p)
    (hq : ∀ p, 1+2*Q p ≤ exp K) (X : Configuration n) (i : Fin n) :
    1 + ∑ j, edgeWeights (weightedPair n τ Q) X (link i j) ≤ exp K := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 from (Fin.pos i).ne')
  have he (p : Pair) : weightedPair n τ Q p ≤ (n:ℝ)⁻¹ * (exp K - 1) := by
    refine (mul_le_mul_of_nonneg_right (factor_le ht n) (hp p)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hq p]) (by positivity)
  refine (add_le_add (le_refl _) (sum_le_sum (s := Finset.univ)
    (fun j _ => he (X (link i j).1,X (link i j).2)))).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel_left₀ hn,add_sub_cancel]

theorem Law.delete_le (h : Law f Q) (hτ : 0 ≤ τ) (ht : τ ≤ 1/2)
    (hk : 0 ≤ K) (hq : ∀ p, 1+2*Q p ≤ exp K) (hij : i ≠ j) (X : Configuration n) :
    correction Q τ X - log (remainder Q τ i j X) ≤
      2*(1+2*K)*(chance Q τ X i + chance Q τ X j) := by
  have hp := one_pos.trans_le (h.bulk_lower hτ Finset.univ X)
  have hr := one_pos.trans_le (h.bulk_lower hτ (Finset.univ \ ends (i,j)) X)
  have he : Finset.univ \ ends (i,j) = ((Finset.univ : Finset (Fin n)).erase i).erase j := by
    ext k
    simp [ends]
    tauto
  rw [correction,remainder,← log_div hp.ne' hr.ne',he]
  exact delete_two (Finset.mem_univ i) (mem_erase.mpr ⟨hij.symm,Finset.mem_univ j⟩)
    (fun _ => h.weight_nonneg n hτ _) hk (row_exp ht h.nonneg hq X)

end Tilt

end Matching

end FengWangKac.Boltzmann
