import FengWangKac.BoltzmannSuperlevelGrowth
import FengWangKac.BoltzmannSliceBoundTests

/-! # A single time slice characterizes local boundedness throughout the very soft range -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}

open Partial Partial.Smoothing LocalMass LocalMass.Interior LocalMass.Kato LocalMass.Kato.InteriorTrace
variable {κ : ℝ}
open SliceBound

theorem regular_of_power (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (ht : 0 < T)
    (hm : κ < m) (h : CapMass.Growth (u T) 0 K m) : LocallyBounded u T := by
  have ha : 0 < κ := by linarith
  have h₁ : ν₀ ∈ Ioo (0:ℝ) 1 := ⟨hb.exponent.1,by linarith [S.soft.1]⟩
  have h₂ : κ < -γ := by linarith [h₁.1]
  obtain ⟨j,hj,hj'⟩ := exists_between (show -γ < 3 by linarith [S.soft.1])
  obtain ⟨π₁⟩ := CapMass.powers ha h₁ (show j ∈ Ioo κ 3 from ⟨h₂.trans hj,hj'⟩)
  obtain ⟨n,hn⟩ := exists_nat_gt (j/π₁.η)
  have hn' : 0 < n := by
    exact_mod_cast (lt_trans (div_pos (ha.trans (h₂.trans hj)) π₁.position) hn)
  have hy : j ≤ π₁.η*n := by
    rw [mul_comm]
    exact ((div_lt_iff₀ π₁.position).mp hn).le
  have hw := Kato.window hl hb h₁.2 hk ((h₂.trans hj).trans hj').le he ht
    (h.trace hl ht.le ha hm n)
  exact regular_of_growth hl hb hj (CapMass.regular_interval hl hb h₁.2 he ha
    (h₂.trans hj) π₁ hn' hy hw)

theorem regular_power_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (ht : 0 < T) :
    LocallyBounded u T ↔ ∃ m > κ, ∃ K, CapMass.Growth (u T) 0 K m := by
  constructor
  · rintro ⟨d,hd,M,hM,hm⟩
    exact ⟨3,by linarith only [he,S.soft.1,hb.exponent.1],_,
      CapMass.of_bounded (hl.density _ ht.le) (hm _ (mem_ball_self hd)) hM.le le_rfl⟩
  rintro ⟨_,hm,_,h⟩
  exact regular_of_power hl hb he hk ht hm h

theorem regular_height_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) (ht : 0 < T) :
    LocallyBounded u T ↔ FiniteHeight (u T) := by
  constructor
  · rintro ⟨d,hd,M,hM,hm⟩
    exact ⟨M,hM.le,hm T (mem_ball_self hd)⟩
  rintro ⟨M,hM,hm⟩
  exact regular_of_power hl hb rfl (by linarith : 2 ≤ -(γ+ν₀)) ht
    (by linarith [S.soft.1,hb.exponent.1] : -(γ+ν₀) < 3)
    (CapMass.of_bounded (hl.density _ ht.le) hm hM le_rfl)

theorem regular_trace_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hn : Admissible κ ν₀ n) (ht : 0 < T) :
    LocallyBounded u T ↔ Trace (u T) κ n := by
  rw [regular_power_iff hl hb he hk ht]
  constructor
  · rintro ⟨_,hm,_,h⟩
    exact h.trace hl ht.le (by linarith) hm n
  intro h
  obtain ⟨hn,j,hj,p,hp⟩ := hn
  have hu : ν₀ < 1 := by linarith only [S.soft.1,he,hk]
  have hw := Kato.window hl hb hu hk (hj.1.trans hj.2).le he ht h
  obtain ⟨s,hs,K,_,hK⟩ := CapMass.regular_interval hl hb hu he
    (by linarith) hj.1 p hn hp hw
  exact ⟨j,hj.1,K,hK T (right_mem_Icc.mpr hs.2.le)⟩

theorem regular_inverse_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hn : Admissible κ ν₀ n) (ht : 0 < T) :
    LocallyBounded u T ↔ ∃ B ≥ (0:ℝ), Inverse (u T) κ (n+1) B := by
  have hk' : 0 < κ := by linarith
  constructor
  · intro hh
    obtain ⟨m,hm,K,h⟩ := (regular_power_iff hl hb he hk ht).mp hh
    exact inverse_of_power hl ht.le h hk' hm (Nat.succ_pos _)
  rintro ⟨B,hB,h⟩
  exact (regular_trace_iff hl hb he hk hn ht).mpr
    (trace_of_test hl hb hk he ht (h.test (hl.density _ ht.le) hk' hB))

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity
