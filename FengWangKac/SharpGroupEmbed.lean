import FengWangKac.SharpGroupPermutation

/-!
# Embedding one rectangular group in all the rows
-/

noncomputable section
open Finset
namespace FengWangKac.Sharp.Ghost

variable {N n : ℕ} {E : Type*} {I J : Fin n → Fin N}

def embedRows [AddCommMonoid E] (I J : Fin n → Fin N) (U : Fin N → Fin N → E)
    (σ : Relabel N) (j : Fin N) :=
  ∑ b, ∑ a, if σ (J b) = j then U (σ (I a)) j else 0

theorem embed_average [AddCommMonoid E] (hd : ∀ a b, I a ≠ J b)
    (U : Fin N → Fin N → E) (j : Fin N) :
    (N*(N-1)) • (∑ σ, embedRows I J U σ j) =
      n • n • Fintype.card (Relabel N) • (∑ i ∈ univ.erase j, U i j) := by
  let f (l i : Fin N) := if l = j then U i j else 0
  have h (a b) := pair_average (hd a b).symm f
  have hf : (∑ l, ∑ i ∈ univ.erase l, f l i) = ∑ i ∈ univ.erase j, U i j := by
    rw [sum_eq_single j]
    · simp [f]
    · intro l _ hl
      simp [f,hl]
    · simp
  have hu (b) : (N*(N-1)) • (∑ σ : Relabel N, ∑ a, f (σ (J b)) (σ (I a))) =
      n • Fintype.card (Relabel N) • (∑ i ∈ univ.erase j, U i j) := by
    rw [sum_comm,Finset.smul_sum]
    simp_rw [fun a => h a b,hf]
    simp
  change (N*(N-1)) • (∑ σ : Relabel N, ∑ b, ∑ a, f (σ (J b)) (σ (I a))) = _
  rw [sum_comm,Finset.smul_sum]
  simp_rw [hu]
  simp

theorem embed_square [NormedAddCommGroup E] (hj : Function.Injective J)
    (I : Fin n → Fin N) (U : Fin N → Fin N → E) (σ : Relabel N) :
    (∑ j, ‖embedRows I J U σ j‖^2) =
      ∑ b, ‖∑ a, U (σ (I a)) (σ (J b))‖^2 := by
  have h (b) : embedRows I J U σ (σ (J b)) = ∑ a, U (σ (I a)) (σ (J b)) := by
    unfold embedRows
    rw [sum_eq_single b]
    · simp
    · intro c _ hc
      simp [hj.ne hc]
    · simp
  simp_rw [← h]
  exact (Fintype.sum_of_injective (fun b => σ (J b)) (σ.injective.comp hj)
    (fun b => ‖embedRows I J U σ (σ (J b))‖^2)
    (fun j => ‖embedRows I J U σ j‖^2) (fun j hj => by
      have he (b) : σ (J b) ≠ j := fun he => hj ⟨b,he⟩
      simp [embedRows,he]) (fun _ => rfl)).symm

end FengWangKac.Sharp.Ghost
