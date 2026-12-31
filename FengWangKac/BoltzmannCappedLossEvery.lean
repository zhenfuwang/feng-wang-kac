import FengWangKac.BoltzmannCappedLossSelection

/-! # Testing individual singular times by integrating maximal ball masses on the left -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CappedLoss
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}

open LocalMass LocalMass.Interior LocalMass.Kato
open MassTime (radius_pos radius_one twice)
variable {P₂ : ℕ → ℝ → ℝ} {W₂ : ℕ → ℝ}
open Partial Partial.Smoothing CapMass CriticalTrace

open Partial.Smoothing

theorem every_concentration (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) (hs : s ∈ Ico (0:ℝ) T) (ht : T ∈ singular u)
    (hK : K < threshold b γ) :
    ∀ᶠ n : ℕ in atTop, K*n < sumCost (charge u γ) s T n := by
  by_contra he
  have hh : ∃ᶠ n : ℕ in atTop, sumCost (charge u γ) s T n ≤ K*n := by
    simpa only [not_eventually,not_lt] using he
  obtain ⟨r,hr,hr'⟩ := exists_between hs.2
  obtain ⟨y,hy,hy'⟩ := select hl hb hc (show s ∈ Ico (0:ℝ) r from ⟨hs.1,hr⟩)
    (C := K) (hh.mono fun n hn => (sum_mono hl hs.1 le_rfl hr'.le n).trans hn)
  have h₀ := hs.1.trans_lt hy.1
  have h₁ : y ∈ Ico (0:ℝ) T := ⟨h₀.le,hy.2.trans_lt hr'⟩
  obtain ⟨N,hN⟩ := (bills hl h₁.1 T).concentration hl hb hc h₁ ht
    ((regular_height_iff hl hb hc h₀).mp hy') K hK
  obtain ⟨n,hn,he'⟩ := frequently_atTop.mp hh N
  exact (hN n hn).not_ge ((sum_mono hl hs.1 hy.1.le le_rfl n).trans he')

theorem check_at (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) (ht : 0 < T) :
    Check b γ u T ↔ LocallyBounded u T := by
  constructor
  · rintro ⟨s,hs,K,hK,hh⟩
    by_contra he
    obtain ⟨N,hN⟩ := eventually_atTop.1 (every_concentration hl hb hc hs ⟨ht,he⟩ hK)
    obtain ⟨n,hn,hn'⟩ := hh N
    exact (hN n hn).not_ge hn'
  rintro ⟨d,hd,M,hM,hm⟩
  let s := max 0 (T-d)
  have hs : s ∈ Ico (0:ℝ) T := ⟨le_max_left _ _,max_lt ht (sub_lt_self _ hd)⟩
  apply (check_iff hl).mpr
  apply MorreyTest.left _ b S.soft
  refine morrey_of_height hl hs hM.le (fun y hy => hm y ?_)
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  exact ⟨by linarith only [hy.1,show T-d ≤ s from le_max_right _ _],
    by linarith only [hy.2,hd]⟩

end CappedLoss
end FengWangKac.Boltzmann.Continuation.Viscosity
