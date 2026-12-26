import FengWangKac.SharpGhostSample
import Mathlib.GroupTheory.Perm.Basic

/-!
# Uniform random partitions and ordered pairs of distinct labels

The sum over all relabellings of a fixed ordered pair is independent
of that pair. We use this identity without evaluating a factorial.
-/

noncomputable section
open Finset
namespace FengWangKac.Sharp.Ghost

variable {N n m : ℕ} {E : Type*} [AddCommMonoid E]

abbrev Relabel (N : ℕ) := Equiv.Perm (Fin N)

theorem pair_permutation {a b i j : Fin N} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ σ : Relabel N, σ a = i ∧ σ b = j := by
  let τ := Equiv.swap a i
  have ha : τ a = i := Equiv.swap_apply_left _ _
  have hb : i ≠ τ b := ha ▸ (show τ a ≠ τ b from τ.injective.ne hab)
  exact ⟨Equiv.swap (τ b) j * τ, by rw [Equiv.Perm.mul_apply,ha,
    Equiv.swap_apply_of_ne_of_ne hb hij], by rw [Equiv.Perm.mul_apply,Equiv.swap_apply_left]⟩

theorem sum_relabel {a b i j : Fin N} (hab : a ≠ b) (hij : i ≠ j) (f : Fin N → Fin N → E) :
    (∑ σ : Relabel N, f (σ a) (σ b)) = ∑ σ : Relabel N, f (σ i) (σ j) := by
  obtain ⟨τ,ha,hb⟩ := pair_permutation hab hij
  have he := Equiv.sum_comp (Equiv.mulRight τ) (fun σ => f (σ a) (σ b))
  simpa only [Equiv.coe_mulRight,Equiv.Perm.mul_apply,ha,hb] using he.symm

theorem sum_excluding (σ : Relabel N) (i : Fin N) (g : Fin N → E) :
    (∑ j ∈ univ.erase i, g (σ j)) = ∑ j ∈ univ.erase (σ i), g j := by
  refine sum_bij (fun j _ => σ j) ?_ (fun _ _ _ _ he => σ.injective he) ?_ (fun _ _ => rfl)
  · exact fun _ h => mem_erase.mpr ⟨σ.injective.ne (mem_erase.mp h).1,mem_univ _⟩
  · intro k hk
    refine ⟨σ.symm k,mem_erase.mpr ⟨?_,mem_univ _⟩,σ.apply_symm_apply k⟩
    exact fun he => (mem_erase.mp hk).1 ((σ.apply_symm_apply k).symm.trans (congrArg σ he))

theorem pair_average {a b : Fin N} (hab : a ≠ b) (f : Fin N → Fin N → E) :
    (N*(N-1)) • (∑ σ : Relabel N, f (σ a) (σ b)) =
      Fintype.card (Relabel N) • (∑ i, ∑ j ∈ univ.erase i, f i j) := by
  have h (i : Fin N) :
      (N-1) • (∑ σ : Relabel N, f (σ a) (σ b)) =
        ∑ j ∈ univ.erase i, ∑ σ : Relabel N, f (σ i) (σ j) := by
    rw [← show (univ.erase i).card = N-1 by
      rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin],← sum_const]
    exact sum_congr rfl fun _ hj => sum_relabel hab (mem_erase.mp hj).1.symm f
  rw [mul_smul]
  calc
    _ = ∑ i : Fin N, ∑ j ∈ univ.erase i, ∑ σ : Relabel N, f (σ i) (σ j) := by
      simp_rw [← h]
      simp
    _ = ∑ σ : Relabel N, ∑ i, ∑ j ∈ univ.erase i, f (σ i) (σ j) := by
      rw [sum_comm (f := fun (σ : Relabel N) (i : Fin N) => ∑ j ∈ univ.erase i, f (σ i) (σ j))]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      have he (σ : Relabel N) :
          (∑ i, ∑ j ∈ univ.erase i, f (σ i) (σ j)) = ∑ i, ∑ j ∈ univ.erase i, f i j := by
        simp_rw [fun i => sum_excluding σ i (f (σ i))]
        exact Equiv.sum_comp σ (fun i => ∑ j ∈ univ.erase i, f i j)
      simp_rw [he]
      simp

end FengWangKac.Sharp.Ghost
