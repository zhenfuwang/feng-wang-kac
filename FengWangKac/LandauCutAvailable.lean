import FengWangKac.LandauCutSquareWeight

/-! # Simultaneous ellipticity, trace and first derivative constants -/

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

structure Geometry (ε R : ℝ) (u : ℝ → Velocity → ℝ) (τ L c C : ℝ) : Prop where
  large : 1 ≤ R
  trace : TraceBound ε u τ L
  elliptic : Elliptic ε u τ c
  first : ∀ t ∈ Icc 0 τ, First ε (u t) C

theorem uniform_geometry (hB : 0 < B) (hT : 0 < T) (hK : 0 < K)
    (hd : 0 < d) (hA : 0 < A) :
    ∃ R₀ ≥ (1:ℝ), ∃ L > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ),
      ∀ ⦃ε R f u τ⦄, Solution ε R B T f u τ → ε ≤ 1 → R₀ ≤ R →
        (∀ x, f x ≤ K * weight 3 x) → Lower f R d A → Geometry ε R u τ L c C := by
  obtain ⟨R₀,_,L,hL,c,hc,hl⟩ := uniform_elliptic hB hT hK hd hA
  obtain ⟨C,hC,hk⟩ := uniform_first hB T hK
  refine ⟨max 1 R₀,le_max_left _ _,L,hL,c,hc,C,hC,?_⟩
  intro ε R f u τ hu he hr hf hg
  obtain ⟨ht,hs⟩ := hl hu he ((le_max_right _ _).trans hr)
    (fun x => (hf x).trans (mul_le_mul_of_nonneg_left (weight_anti (by decide : 2 ≤ 3) x) hK.le)) hg
  exact ⟨(le_max_left _ _).trans hr,ht,hs,hk hu hf⟩

theorem global_dissipation (n : ℕ) (hi : 3 ≤ m₀) (hm : 0 < M) (hc : 0 < c) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ ⦃ε R B f x S⦄, 0 < ε → 1 ≤ R → Data (2*R) B f →
      Frame ε f x S → Coercive c x S → First ε f C → Decay n m₀ M f →
      Dissipates (n+1) m₀ K (bernsteinCutoff R x) S f (rhs ε R f) x := by
  obtain ⟨A,ha,h⟩ := higher_entry hm
  obtain ⟨K,hK,hk⟩ := uniform_dissipation (Nat.succ_pos n) ha hm hC hc
  refine ⟨K,hK,?_⟩
  intro ε R B f x S he hr hf hS hs hh hp
  have hR := zero_lt_one.trans_le hr
  refine hk he hr hf hS hs hh (fun I hi => hp I (by omega) x) ?_
  intro i j I hI
  exact h he (by positivity) hf.support hf.smooth (hp.weaken le_rfl hi) i j I hI x

end Cut

end Landau

end FengWangKac
