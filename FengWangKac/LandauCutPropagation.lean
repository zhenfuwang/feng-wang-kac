import FengWangKac.LandauCutPropagate

/-! # Uniform propagation at every derivative order present initially -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

theorem propagate (n : ℕ) (T : ℝ) (hi : 3 ≤ m₀) (hB : 0 < B) (ha : 0 < A)
    (hl : 0 < L) (hc : 0 < c) (hC : 0 < C) :
    ∃ H : ℝ, 0 < H ∧ ∀ ⦃ε R f u τ⦄, Solution ε R B T f u τ → Geometry ε R u τ L c C →
      Decay n m₀ A f → ∀ t ∈ Icc 0 τ, Decay n m₀ H (u t) := by
  induction n with
  | zero =>
    obtain ⟨H,hH,hh⟩ := uniform_decay hB T (show 2 ≤ m₀ by omega) ha
    refine ⟨H,hH,?_⟩
    intro ε R f u τ hu _ hf t ht I hI x
    have he : I = [] := List.length_eq_zero_iff.mp (by omega)
    rw [he,nil,abs_of_nonneg (hu.nonneg ht x)]
    exact hh hu (fun y => (le_abs_self _).trans (hf [] le_rfl y)) t ht x
  | succ n ih =>
    obtain ⟨M,hm,h⟩ := ih
    obtain ⟨H,hH,hh⟩ := propagate_succ n T hi ha hm hl hc hC
    exact ⟨H,hH,fun _ _ _ _ _ hu hg hf =>
      hh hu hg hf (h hu hg (hf.weaken (Nat.le_succ n) le_rfl))⟩

theorem propagation (n : ℕ) (hi : 3 ≤ m₀) (hB : 0 < B) (hT : 0 < T)
    (ha : 0 < A) (hd : 0 < d) (hK : 0 < K) :
    ∃ R₀ ≥ (1:ℝ), ∃ H > (0:ℝ), ∀ ⦃ε R f u τ⦄, Solution ε R B T f u τ →
      ε ≤ 1 → R₀ ≤ R → Decay n m₀ A f → Lower f R d K →
      ∀ t ∈ Icc 0 τ, Decay n m₀ H (u t) := by
  obtain ⟨R₀,hr,L,hl,c,hc,C,hC,hg⟩ := uniform_geometry hB hT ha hd hK
  obtain ⟨H,hH,hh⟩ := propagate n T hi hB ha hl hc hC
  refine ⟨R₀,hr,H,hH,?_⟩
  intro ε R f u τ hu he hR hf h
  exact hh hu (hg hu he hR (fun x => (le_abs_self _).trans
    (hf.weaken le_rfl hi [] (Nat.zero_le _) x)) h) hf

end Cut

end Landau

end FengWangKac
