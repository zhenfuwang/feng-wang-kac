import FengWangKac.BoltzmannFocusInterpolation

/-! # A single critical weighted inverse moment characterizes classical continuation -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

open Partial Partial.Smoothing Terminal

/-- The integer is determined before the datum or the time horizon is chosen. -/
def Admissible (κ ν₀ : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ ∃ j ∈ Ioo κ 3, ∃ p : CapMass.Powers κ ν₀ j, j ≤ p.η*n

theorem admissible_exists (hk : κ ∈ Ico (2:ℝ) 3) (hν : ν₀ ∈ Ioo (0:ℝ) 1) :
    ∃ n : ℕ, Admissible κ ν₀ n := by
  obtain ⟨j,hj,p,n,hn,h⟩ := CapMass.index_exists (by linarith [hk.1] : 0 < κ) hk.2 hν
  exact ⟨n,hn,j,hj,p,h⟩

theorem infinite_potential (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (he : κ = -(γ+ν₀)) (hκ : 2 ≤ κ)
    (hn : Admissible κ ν₀ n) (ht : FiniteLife b γ f T) (B : ℝ) (hB : 0 ≤ B) :
    ¬ Inverse (u T) κ (n+1) B := by
  rintro h
  obtain ⟨hn,j,hj,p,hp⟩ := hn
  have hu : κ < 3 := by linarith [S.soft.1,hb.exponent.1]
  have hν : ν₀ < 1 := by linarith [S.soft.1]
  have hk : 0 < κ := by linarith
  have h₁ := trace_of_test hl hb hκ he ht.1 (h.test (hl.density _ ht.1.le) hk hB)
  have h₂ := window hl hb hν hκ hu.le he ht.1 h₁
  exact CapMass.exclude_interval hl hf hb hg hd he hk ⟨hj.1,hj.2.le⟩ ht
    (CapMass.regular_interval hl hb hν he hk hj.1 p hn hp h₂)

theorem inverse_iff (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (he : κ = -(γ+ν₀)) (hκ : 2 ≤ κ)
    (hn : Admissible κ ν₀ n) :
    (∀ t > 0, ∃ B ≥ (0:ℝ), Inverse (u t) κ (n+1) B) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  constructor
  · intro hh
    rcases lifespan hf hb S.soft with h|⟨T,hT⟩
    · apply (CapMass.slice_iff hl hf hb hg hd he hκ).mp
      intro t ht
      obtain ⟨q,_,K,_,_,_,hi,hq⟩ := h t ht
      have ht' := right_mem_Icc.mpr ht.le
      exact ⟨K,(hl.agreement hq hi ht').mono fun _ hv =>
        hv.trans_le ((hq.slice _ ht').bounds.upper_const _)⟩
    obtain ⟨B,hB,h₁⟩ := hh T hT.1
    exact (infinite_potential hl hf hb hg hd he hκ hn hT B hB h₁).elim
  intro h t ht
  obtain ⟨M,hM⟩ := (CapMass.slice_iff hl hf hb hg hd he hκ).mpr h t ht
  have h' := CapMass.of_bounded (hl.density t ht.le)
    (hM.mono fun _ hv => hv.trans (le_max_left M 0)) (le_max_right M 0) (le_refl 3)
  exact inverse_of_power hl ht.le h' (by linarith) (by linarith [S.soft.1,hb.exponent.1])
    (Nat.succ_pos _)

end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
