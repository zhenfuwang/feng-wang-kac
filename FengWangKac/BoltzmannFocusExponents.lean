import FengWangKac.BoltzmannFocusDrift

/-! # A consistent choice of powers for the localized comparison -/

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

structure Indices (κ ν₀ : ℝ) where
  k : ℝ
  j : ℝ
  ℓ : ℝ
  m : ℝ
  q : ℝ
  n : ℕ
  band : k ∈ Ioo (0:ℝ) 1
  returns : κ < 3*k
  aperture : 1 < j
  split : j < ℓ
  spread : ℓ < q
  scale : 0 < m
  index : 3 ≤ n
  local_cost : k*ν₀+6*ℓ+2*κ < m
  frozen : k*ν₀+κ+5*j < ℓ
  angular : k*ν₀+κ < j*ν₀
  remote : k*ν₀+κ+m < q*ν₀
  shift : k*ν₀+κ+j < q
  tail : m+κ < 2*n

theorem indices (hk : κ ∈ Ico (2:ℝ) 3) (hν : 0 < ν₀) :
    Nonempty (Indices κ ν₀) := by
  obtain ⟨k,hk',hk''⟩ := exists_between (show κ/3 < 1 by linarith [hk.2])
  let j := max 2 ((k*ν₀+κ)/ν₀+1)
  have hj := le_max_left (2:ℝ) ((k*ν₀+κ)/ν₀+1)
  have hj' : k*ν₀+κ < j*ν₀ :=
    (div_lt_iff₀ hν).mp ((lt_add_one _).trans_le (le_max_right _ _))
  let ℓ := k*ν₀+κ+5*j+1
  let m := k*ν₀+6*ℓ+2*κ+1
  let q := max (ℓ+k*ν₀+κ+j+1) ((k*ν₀+κ+m)/ν₀+1)
  have hq : ℓ+k*ν₀+κ+j+1 ≤ q := le_max_left _ _
  have hq' : k*ν₀+κ+m < q*ν₀ :=
    (div_lt_iff₀ hν).mp ((lt_add_one _).trans_le (le_max_right _ _))
  have hk₀ : 0 < k := by linarith [hk.1]
  have ha := mul_pos hk₀ hν
  have hj₀ : 2 ≤ j := hj
  have hl : j < ℓ := by unfold ℓ; linarith [hk.1]
  have hm : 0 < m := by unfold m; linarith [hk.1]
  obtain ⟨n,hn⟩ := exists_nat_gt (m+κ+1)
  have hn' : (3:ℝ) ≤ n := by linarith [hk.1]
  refine ⟨⟨k,j,ℓ,m,q,n,⟨hk₀,hk''⟩,by linarith,by linarith,hl,by linarith [hk.1],
    hm,by exact_mod_cast hn',lt_add_one _,lt_add_one _,hj',hq',by linarith,?_⟩⟩
  linarith

def localSize (n : ℕ) (ε R κ : ℝ) := 2*52^n*ε*R^κ
def remoteSize (P R κ : ℝ) := P*R^κ

end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
