import FengWangKac.BoltzmannMorreyDataTransfer
import FengWangKac.BoltzmannBackwardContact

/-! # Closing the moment and spatial estimates by first contact -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
open LocalMass.Interior
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}

variable {π₁ : Powers κ ν₀ j}
namespace MorreyData
open Frozen.Portion
open Relaxation
variable {N₀ N₁ X₂ C₂ M₀ M₁ B₁ a₁ c₁ L₁ H₁ T₁ U₁ V₁ Z₀ : ℝ} {u₀ : ℝ → Velocity → ℝ} {k k₁ k₂ : ℕ}

def Stable (b : Angular) (γ j τ W N₀ X η M : ℝ) (w : Velocity) (n : ℕ) : Prop :=
  ∀ ⦃f : Velocity → ℝ⦄ ⦃S : Scheme b γ f⦄ ⦃φ : ℕ → ℕ⦄ ⦃u u₀ : ℝ → Velocity → ℝ⦄
    ⦃T c C a A L : ℝ⦄, S.Limit φ u → LogSolution b γ u₀ T c C a A L → u₀ 0 = f →
    Growth f 0 W j → moment (2*(n+6)) f ≤ N₀ → velocityEntropy f (thermal τ w) ≤ η →
    ∀ t ∈ Icc (0:ℝ) T, Growth (u t) 0 X j ∧ moment (2*(n+6)) (u₀ t) ≤ M

theorem stability (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hκ : 2 ≤ κ) (hj : j ∈ Ioo κ 3) :
    ∃ n : ℕ, ∀ ⦃τ : ℝ⦄, 0 < τ → ∀ (w : Velocity) (W N₀ : ℝ),
      ∃ X > (0:ℝ), ∃ η > (0:ℝ), ∃ M, Stable b γ j τ W N₀ X η M w n := by
  obtain ⟨n,hn,h⟩ := radius hγ hb he hκ hj
  refine ⟨n,?_⟩
  intro τ hτ w W N₀
  obtain ⟨K,hK,hk⟩ := SpatialMoment.from_growth hγ n (base_one hτ) N₀
  let M := N₀+K+1
  obtain ⟨X,hX,δ,hd,hp⟩ := h hτ w W M
  refine ⟨X,hX,δ^2/2,by positivity,M,?_⟩
  intro f S φ u u₀ T c C a A L hl hu hi hW hN hv
  have h₀ : moment (2*(n+6)) (u₀ 0) ≤ N₀ := by rwa [hi]
  have h₂ := (Uniform.moment_le hu.initial (by omega : 0 < 2*(n+6))
    (by omega : 2 ≤ 2*(n+6))).trans h₀
  have hm (t) (ht : t ∈ Icc (0:ℝ) T) : moment (2*(n+6)) (u₀ t) ≤ M := by
    by_contra! hx
    have hz : moment (2*(n+6)) (u₀ 0) < M := by unfold M; linarith only [h₀,hK]
    obtain ⟨r,hr,hr',hs⟩ := Backward.first_zero
      (((moment_continuous (by omega : 0 < n+6) hu).mono (Icc_subset_Icc_right ht.2)).sub
        (continuousOn_const (c := M))) (sub_neg.mpr hz) (sub_nonneg.mpr hx.le) ht.1
    have h₃ : moment (2*(n+6)) (u₀ r) = M := sub_eq_zero.mp hr'
    have h₄ : r ∈ Icc (0:ℝ) T := ⟨hr.1.le,hr.2.trans ht.2⟩
    have h₅ (s) (hs' : s ∈ Icc (0:ℝ) r) : moment (2*(n+6)) (u₀ s) ≤ M := by
      rcases hs'.2.eq_or_lt with hsr|hsr
      · exact hsr.symm ▸ h₃.le
      exact (sub_neg.mp (hs _ ⟨hs'.1,hsr⟩)).le
    have hg := hp.interval hl hb.folded hu hi hW hn hτ hd hv h₄ h₅
    have hb' := hk hb.folded ⟨le_rfl,hγ.2⟩ hu h₂ r h₄
      (fun s hs' => (hg s ⟨hs'.1.le,hs'.2.le⟩).2)
    unfold M at h₃
    linarith only [h₃,hb',h₀]
  have hg := hp.interval hl hb.folded hu hi hW hn hτ hd hv (right_mem_Icc.mpr hu.time) hm
  exact fun t ht => ⟨(hg t ht).1,hm t ht⟩

end MorreyData
end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
