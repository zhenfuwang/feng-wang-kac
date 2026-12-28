import FengWangKac.LandauCutGainStep

/-! # All positive-time spatial orders from first-order initial bounds -/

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

theorem smooth_interior (n : ℕ) (hi : 3 ≤ m₀) (hB : 0 < B) (hT : 0 < T)
    (ha : 0 < A) (hl : 0 < L) (hc : 0 < c) (hC : 0 < C) (hδ : 0 < δ) :
    ∃ H : ℝ, 0 < H ∧ ∀ ⦃ε R r f u τ⦄, Solution ε R B T f u τ →
      Geometry ε R u τ L c C → 1 ≤ r → 8^n*r ≤ R → Decay 1 (m₀+n) A f →
      ∀ t ∈ Icc δ τ, LocalDecay r (n+1) m₀ H (u t) := by
  induction n generalizing m₀ δ with
  | zero =>
    obtain ⟨H,hH,hh⟩ := propagate 1 T hi hB ha hl hc hC
    exact ⟨H,hH,fun _ _ r _ _ _ hu hg _ _ hf t ht =>
      (hh hu hg hf t (Icc_subset_Icc hδ.le le_rfl ht)).localize r⟩
  | succ n ih =>
    obtain ⟨M,hM,hm⟩ := ih (show 3 ≤ m₀+1 by omega) (half_pos hδ)
    obtain ⟨K,hK,hk⟩ := propagate 1 T (show 3 ≤ m₀+(n+1) by omega) hB ha hl hc hC
    obtain ⟨H,hH,hh⟩ := smoothing_step (Nat.succ_pos n) hi hT hδ hM hK hl hc hC
    refine ⟨H,hH,?_⟩
    intro ε R r f u τ hu hg hr hR hf
    rw [pow_succ,mul_assoc] at hR
    have h' : 8*r ≤ R := (le_mul_of_one_le_left (by linarith : 0 ≤ 8*r)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8) (n := n))).trans hR
    refine hh hu hg hr (by linarith) (fun t ht => (hk hu hg hf t ht).bounded (by omega)) ?_
    exact hm hu hg (by linarith) hR (by rwa [show m₀+1+n = m₀+(n+1) by omega])

theorem smoothing (n : ℕ) (hi : 3 ≤ m₀) (hB : 0 < B) (hT : 0 < T)
    (ha : 0 < A) (hd : 0 < d) (hK : 0 < K) (hδ : 0 < δ) :
    ∃ R₀ ≥ (1:ℝ), ∃ H > (0:ℝ), ∀ ⦃ε R r f u τ⦄, Solution ε R B T f u τ →
      ε ≤ 1 → R₀ ≤ R → 1 ≤ r → 8^n*r ≤ R → Decay 1 (m₀+n) A f → Lower f R d K →
      ∀ t ∈ Icc δ τ, LocalDecay r (n+1) m₀ H (u t) := by
  obtain ⟨R₀,hr,L,hl,c,hc,C,hC,hg⟩ := uniform_geometry hB hT ha hd hK
  obtain ⟨H,hH,hh⟩ := smooth_interior n hi hB hT ha hl hc hC hδ
  refine ⟨R₀,hr,H,hH,?_⟩
  intro ε R r f u τ hu he hR hr' hR' hf h
  have hv := hf.weaken le_rfl (show 3 ≤ m₀+n by omega)
  exact hh hu (hg hu he hR (fun x => (le_abs_self _).trans (hv [] (by simp) x)) h)
    hr' hR' hf

end Cut

end Landau

end FengWangKac
