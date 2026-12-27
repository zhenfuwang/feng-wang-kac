import FengWangKac.BoltzmannTiltVariation

/-! # Passing a symmetric increment estimate to the entire partition sum -/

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
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}

def incident (Q : Pair → ℝ) (τ : ℝ) (I : Finset (Fin n)) (X : Configuration n) (p : Pair) :=
  (weightedPair n τ Q p + weightedPair n τ Q p.swap) * bulk Q τ I X +
    2 * (∑ k ∈ I, jointSum (weightedPair n τ Q) p (X k) * bulk Q τ (I.erase k) X) +
    ∑ k ∈ I, ∑ l ∈ I.erase k, jointProduct (weightedPair n τ Q) p (X k) (X l) *
      bulk Q τ ((I.erase k).erase l) X

theorem incident_eq (Q : Pair → ℝ) (τ : ℝ) (I : Finset (Fin n)) (X : Configuration n) (p : Pair) :
    incident Q τ I X p = touched Q τ I X p + touched Q τ I X p.swap := by
  unfold incident touched arm cross jointSum jointProduct
  simp only [Prod.fst_swap,Prod.snd_swap,add_mul,sum_add_distrib]
  ring

namespace Law
variable (h : Law f Q)
include h

theorem motion (ht : 0 ≤ τ) (hm : Motion Q p₁ p₂ C)
    (I : Finset (Fin n)) (X : Configuration n) :
    Varies C (incident Q τ I X p₁) (incident Q τ I X p₂) := by
  have hw := hm.weighted ht n
  have hb (I : Finset (Fin n)) : 0 ≤ bulk Q τ I X :=
    zero_le_one.trans (h.bulk_lower ht I X)
  unfold incident
  refine Varies.add (Varies.add (hw.shared.right (hb I)) (Varies.scale ?_ (by norm_num))) ?_
  · exact Varies.sum I (fun k _ => (hw.one (X k)).right (hb _))
  exact Varies.sum I (fun k _ => Varies.sum (I.erase k)
    (fun l _ => (hw.two (X k) (X l)).right (hb _)))

theorem change (ht : 0 ≤ τ) (hij : i ≠ j) (he : ∀ k ∈ others i j, Y k = X k)
    (hm : Motion Q (X i,X j) (Y i,Y j) C) :
    |bulk Q τ Finset.univ Y - bulk Q τ Finset.univ X| ≤
      C * (bulk Q τ Finset.univ X - remainder Q τ i j X) := by
  have hd := h.motion ht hm (others i j) X
  have hx : ∀ k ∈ others i j, X k = X k := fun _ _ => rfl
  rw [Varies,incident_eq,incident_eq,Prod.swap_prod_mk,Prod.swap_prod_mk,
    h.touched_pair τ hij hx,h.touched_pair τ hij he,← mul_sub,sub_sub_sub_cancel_right,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at hd
  linarith only [hd]

theorem collision_change (ht : 0 ≤ τ) (hij : i ≠ j) (X : Configuration n)
    (hm : Motion Q (extract i j X) (outgoing (extract i j X) σ) C) :
    |bulk Q τ Finset.univ (collide i j X σ) - bulk Q τ Finset.univ X| ≤
      C * (bulk Q τ Finset.univ X - remainder Q τ i j X) := by
  rw [← extract_collide hij X σ] at hm
  exact h.change ht hij (fun k hk => collide_unaffected _ _ (mem_others.mp hk).1
    (mem_others.mp hk).2) hm

end Law

end Tilt

end Matching

end FengWangKac.Boltzmann
