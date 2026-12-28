import FengWangKac.LandauCutGain

/-! # One positive-time gain with a controlled loss of polynomial weight -/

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

theorem smoothing_step (hn : 0 < n) (hi : 3 ≤ m₀) (hT : 0 < T) (hδ : 0 < δ)
    (hm : 0 < M) (hK : 0 < K) (hl : 0 < L) (hc : 0 < c) (hC : 0 < C) :
    ∃ H : ℝ, 0 < H ∧ ∀ ⦃ε R r B f u τ⦄, Solution ε R B T f u τ →
      Geometry ε R u τ L c C → 1 ≤ r → 2*r ≤ R → (∀ t ∈ Icc 0 τ, Bounded (u t) K) →
      (∀ t ∈ Icc (δ/2) τ, LocalDecay (8*r) n (m₀+1) M (u t)) →
      ∀ t ∈ Icc δ τ, LocalDecay r (n+1) m₀ H (u t) := by
  obtain ⟨d,hd,H,hH,hh⟩ := blend_estimate hn (show 3 ≤ m₀+1 by omega) hT hm hK hl hc hC
  have hδ' := half_pos hδ
  refine ⟨M+√(H/(δ/2)),by positivity,?_⟩
  intro ε R r B f u τ hu hg hr hR hb hp t ht
  have ht' : t ∈ Icc (δ/2) τ := ⟨by linarith [ht.1],ht.2⟩
  have hv := hh hu hg hr hR hδ'.le (fun t h => hb t (Icc_subset_Icc hδ'.le le_rfl h)) hp t ht'
  exact gain (zero_lt_one.trans_le hr) hd hδ' (by linarith [ht.1] : δ/2 ≤ t-δ/2) hm (hp t ht') hv

theorem Decay.bounded (h : Decay n m₀ M f) (hi : 2 ≤ m₀) : Bounded f M :=
  fun x => h.weaken le_rfl hi [] (Nat.zero_le _) x

end Cut

end Landau

end FengWangKac
