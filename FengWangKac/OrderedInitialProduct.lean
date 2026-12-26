import FengWangKac.OrderedInitialDifference
import FengWangKac.OrderedInitialSource

/-!
# Centered differences of all commutator terms

The differentiated coefficient has at least one derivative and at most k.
The differentiated density in a diffusion term has at most k+1. Thus
only the latter may need the coupled dissipation bound.
-/

noncomputable section
open Real
open scoped ContDiff

namespace FengWangKac.OrderedInitial
open Higher Bernstein HigherBernstein Ordered
open InitialDifference (diff)

variable {k : ℕ} {K R B H : ℝ} {x h : Velocity} {f g : Velocity → ℝ}
  {S : Velocity → DiffusionFrame}

structure DifferenceData (k : ℕ) (K R : ℝ) (f : Velocity → ℝ)
    (S : Velocity → DiffusionFrame) : Prop where
  pos : 0 < K
  smooth : ContDiff ℝ ∞ f
  regular : Regular (k+2) (entries S)
  derivative : ∀ I : Word, I.length ≤ k+2 → ∀ v, ‖v‖ ≤ R+1 → |partialD I f v| ≤ K
  coefficient : ∀ I : Word, 0 < I.length → I.length ≤ k+2 → ∀ i j v,
    |jet (entries S) I i j v| ≤ K

def changeCost (k : ℕ) (K B : ℝ) :=
  (2^k+1) * ((9+8*π) * productCost K B)

theorem changeCost_pos (k : ℕ) (hk : 0 < K) (hb : 0 < B) : 0 < changeCost k K B := by
  unfold changeCost productCost
  positivity

private theorem diff_sum {ι : Type} [Fintype ι] {g : ι → Velocity → ℝ}
    (hb : ∀ i, |diff (g i) x h| ≤ B) :
    |diff (fun y => ∑ i, g i y) x h| ≤ Fintype.card ι * B := by
  simp only [diff,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i)

private theorem diff_add (f g : Velocity → ℝ) (x h : Velocity) :
    diff (fun v => f v + g v) x h = diff f x h + diff g x h := by
  unfold diff
  ring

private theorem diff_reaction (hd : |diff (fun y => f y * g y) x h| ≤ B) :
    |diff (fun y => 8*π*(f y*g y)) x h| ≤ 8*π*B := by
  have he : diff (fun y => 8*π*(f y*g y)) x h = 8*π*diff (fun y => f y*g y) x h := by
    unfold diff
    ring
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < 8*π)]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

namespace DifferenceData
variable (d : DifferenceData k K R f S)
include d

theorem lower (hx : ‖x‖ ≤ R) (hh : ‖h‖ ≤ 1)
    (I : Word) (hi : I.length ≤ k) :
    |diff (partialD I f) x h| ≤ 9*K*‖h‖^2 :=
  difference hx hh ((HigherBernstein.smooth d.smooth I).differentiable (by simp))
    (fun i => (HigherBernstein.smooth d.smooth (i::I)).differentiable (by simp))
    (fun i j => d.derivative (i::j::I) (by simp; omega))

theorem shift (hx : ‖x‖ ≤ R) (hh : ‖h‖ ≤ 1) (I : Word) (hi : I.length ≤ k+1) :
    Increment (partialD I f) x h K :=
  increment hx hh ((HigherBernstein.smooth d.smooth I).differentiable (by simp))
    (d.derivative _ (by omega) _ (by linarith))
    (fun i => d.derivative (i::I) (by simp; omega))

theorem matrix (hx : ‖x‖ ≤ R) (hh : ‖h‖ ≤ 1)
    (I : Word) (hp : 0 < I.length) (hi : I.length ≤ k) (i j : Fin 3) :
    Increment (jet (entries S) I i j) x h K ∧
    |diff (jet (entries S) I i j) x h| ≤ 9*K*‖h‖^2 := by
  have hd := d.regular.jet_regular (I := I) (by omega) i j
  exact ⟨increment hx hh hd (d.coefficient I hp (by omega) i j x)
    (fun l z _ => d.coefficient (l::I) (by simp) (by simp; omega) i j z),
    difference hx hh hd
      (fun l => d.regular.jet_regular (I := l::I) (by simp; omega) i j)
      (fun l r z _ => d.coefficient (l::r::I) (by simp) (by simp; omega) i j z)⟩

theorem force_difference (hx : ‖x‖ ≤ R) (hh : ‖h‖ ≤ 1)
    (hB : 9*K ≤ B) (hH : ‖h‖^2 ≤ H)
    (hd : ∀ I : Word, I.length = k+1 → |diff (partialD I f) x h| ≤ B*H)
    (I : Index k) : |diff (force f S I) x h| ≤ changeCost k K B * H := by
  have hK := d.pos
  have hb : 0 < B := lt_of_lt_of_le (by positivity) hB
  have h₀ := (sq_nonneg _).trans hH
  let M := productCost K B
  let Q := (9+8*π)*M
  have hM : 0 < M := by unfold M productCost; positivity
  have hQ : 0 < Q := by unfold Q; positivity
  have hscale := mul_le_mul hB hH (sq_nonneg _) hb.le
  have hder (J : Word) (hj : J.length ≤ k+1) :
      |diff (partialD J f) x h| ≤ B*H := by
    rcases hj.eq_or_lt with he|he
    · exact hd _ he
    exact (d.lower hx hh _ (Nat.le_of_lt_succ he)).trans hscale
  have hr (J L : Word) (hj : J.length ≤ k+1) (hl : L.length ≤ k+1) :
      |diff (fun y => 8*π*(partialD J f y * partialD L f y)) x h| ≤ 8*π*(M*H) :=
    diff_reaction (product_bound hK hH (d.shift hx hh J hj) (d.shift hx hh L hl)
      (hder _ hj) (hder _ hl))
  have ht (p : Split) (hp : p ∈ splits (List.ofFn I)) :
      |diff (term (entries S) f p) x h| ≤ Q*H := by
    obtain ⟨ha,hb'⟩ := split_lengths hp
    rw [List.length_ofFn] at hb'
    have hf (i j : Fin 3) :
        |diff (fun y => jet (entries S) p.1 i j y * partialD (i::j::p.2) f y) x h| ≤ M*H := by
      obtain ⟨h₁,h₂⟩ := d.matrix hx hh _ ha (by omega) i j
      have hl : (i::j::p.2).length ≤ k+1 := by simp; omega
      exact product_bound hK hH h₁ (d.shift hx hh _ hl) (h₂.trans hscale) (hder _ hl)
    have hc : |diff (contract (jet (entries S) p.1) (partialD p.2 f)) x h| ≤
        (Fintype.card (Fin 3):ℝ) * (Fintype.card (Fin 3) * (M*H)) :=
      diff_sum (g := fun i y => ∑ j, jet (entries S) p.1 i j y * partialD (i::j::p.2) f y)
        (fun i => diff_sum (g := fun j y => jet (entries S) p.1 i j y * partialD (i::j::p.2) f y)
          (hf i))
    unfold term
    rw [diff_add]
    refine (abs_add_le _ _).trans ((add_le_add hc (hr _ _ (by omega) (by omega))).trans_eq ?_)
    simp only [Q,Fintype.card_fin,Nat.cast_ofNat]
    ring
  have hl (l : List Split) (hl : ∀ p ∈ l, p ∈ splits (List.ofFn I)) :
      |diff (collect (entries S) f l) x h| ≤ l.length * (Q*H) := by
    induction l with
    | nil => simp [diff]
    | cons p l ih =>
      rw [collect_cons,diff_add]
      refine (abs_add_le _ _).trans ((add_le_add (ht p (hl _ (by simp)))
        (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))).trans_eq ?_)
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
  have he := splits_length (List.ofFn I)
  rw [List.length_ofFn] at he
  have hn : ((splits (List.ofFn I)).length:ℝ) ≤ 2^k := by
    exact_mod_cast (show (splits (List.ofFn I)).length ≤ 2^k by omega)
  have hr' := hr [] (List.ofFn I) (by simp) (by simp)
  unfold force
  rw [diff_add]
  refine (abs_add_le _ _).trans ((add_le_add hr'
    ((hl _ (fun _ hp => hp)).trans (mul_le_mul_of_nonneg_right hn (by positivity)))).trans ?_)
  change 8*π*(M*H) + 2^k * (Q*H) ≤ (2^k+1) * Q * H
  unfold Q
  linarith only [mul_nonneg hM.le h₀]

end DifferenceData
end FengWangKac.OrderedInitial
