import FengWangKac.BoltzmannLabels
import FengWangKac.KacMomentumEnergy

/-! # Pair replacement and conservation laws in an arbitrary configuration -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}

open Finset

def collide (i j : Fin n) (V : Configuration n) (σ : Direction) :=
  if i = j then V else replacePair i j V (outgoing (extract i j V) σ)

theorem continuous_extract (i j : Fin n) : Continuous (extract i j) :=
  (continuous_apply i).prodMk (continuous_apply j)

theorem continuous_collide (i j : Fin n) : Continuous (Function.uncurry (collide i j)) := by
  change Continuous (fun q : Configuration n × Direction => collide i j q.1 q.2)
  by_cases h : i = j
  · simp only [collide,h,if_true]
    exact continuous_fst
  simp only [collide,h,if_false]
  exact (continuous_replacePair i j).comp (continuous_fst.prodMk
    (continuous_outgoing.comp (((continuous_extract i j).comp continuous_fst).prodMk continuous_snd)))

theorem extract_collide (h : i ≠ j) (V : Configuration n) (σ : Direction) :
    extract i j (collide i j V σ) = outgoing (extract i j V) σ := by
  rw [collide,if_neg h,extract_replace h]

theorem collide_unaffected (V : Configuration n) (σ : Direction) {k : Fin n}
    (hi : k ≠ i) (hj : k ≠ j) : collide i j V σ k = V k := by
  by_cases h : i = j <;> simp [collide,h,replacePair,hi,hj]

theorem collide_swap (i j : Fin n) (V : Configuration n) (σ : Direction) :
    collide j i V (-σ) = collide i j V σ := by
  by_cases h : i = j
  · simp [collide,h]
  have he : extract j i V = (extract i j V).swap := rfl
  rw [collide,collide,if_neg (Ne.symm h),if_neg h,he,outgoing_swap]
  funext k
  by_cases hi : k = i
  · simp [hi,replacePair,h]
  by_cases hj : k = j <;> simp [replacePair,hj,hi,Ne.symm h]

theorem collide_permute (i j : Fin n) (V : Configuration n) (σ : Direction)
    (ρ : Equiv.Perm (Fin n)) :
    collide i j (V ∘ ρ) σ = collide (ρ i) (ρ j) V σ ∘ ρ := by
  funext k
  by_cases h : i = j <;> simp [collide,extract,replacePair,ρ.injective.eq_iff,h]

@[to_additive]
theorem decompose_prod {M : Type*} [CommMonoid M] (g : Velocity → M) (h : i ≠ j)
    (V : Configuration n) :
    (∏ k, g (V k)) = g (V i) * g (V j) * ∏ k ∈ (univ.erase i).erase j, g (V k) := by
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ _
    (show j ∈ univ.erase i from mem_erase.mpr ⟨h.symm,mem_univ _⟩),mul_assoc]

@[to_additive sum_collide]
theorem product_collide {M : Type*} [CommMonoid M] (g : Velocity → M) (h : i ≠ j)
    (V : Configuration n) (σ : Direction) :
    (∏ k, g (collide i j V σ k)) =
      g (outgoing (extract i j V) σ).1 * g (outgoing (extract i j V) σ).2 *
        ∏ k ∈ (univ.erase i).erase j, g (V k) := by
  rw [decompose_prod g h,← extract_collide h]
  refine congrArg (_ * ·) (prod_congr rfl ?_)
  intro k hk
  rw [collide_unaffected V σ (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]

theorem conserved (i j : Fin n) (V : Configuration n) (σ : Direction) :
    momentumEnergy (collide i j V σ) = momentumEnergy V := by
  by_cases h : i = j
  · simp [collide,h]
  apply Prod.ext
  · change (∑ k, id (collide i j V σ k)) = ∑ k, id (V k)
    rw [sum_collide id h,decompose_sum id h]
    simp only [id,momentum,extract]
  change (∑ k, ‖collide i j V σ k‖^2) = ∑ k, ‖V k‖^2
  rw [sum_collide (fun v => ‖v‖^2) h,decompose_sum (fun v => ‖v‖^2) h]
  exact congrArg (· + _) (energy_outgoing (extract i j V) σ)

end FengWangKac.Boltzmann
