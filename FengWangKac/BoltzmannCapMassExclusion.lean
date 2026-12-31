import FengWangKac.BoltzmannCapMassClassical

/-! # A terminal inverse-moment and local mass criterion on the full critical and supercritical range -/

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

open Partial Partial.Smoothing Terminal

theorem exclude_interval (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (he : κ = -(γ+ν₀)) (hκ : 0 < κ)
    (hj : j ∈ Ioc κ 3) (ht : FiniteLife b γ f T) (hh : LeftGrowth u T j) :
    False := by
  obtain ⟨K,hK,h⟩ := hh.early hl ht hj.2
  obtain ⟨ε,hε,hm⟩ := Morrey.control hb S.soft hg hd hκ (by linarith) f
  obtain ⟨s,hs,hw⟩ := Backward.weighted hb S.soft hg hd hj.1
    (by positivity : 0 < 128*K) hε f T
  have hD : Morrey.Dispersed b γ κ f T ε := by
    refine ⟨s,0,hs,?_⟩
    intro τ c C' a' A L' q hτ hi hq t hz x _ _ _
    exact hw hτ hi hq t hz x (fun _ hr hu =>
      (h t ⟨hz.1,hz.2.trans hτ⟩).transfer (hl.density _ hz.1)
        (hl.agreement hq hi hz) x hr hu)
  obtain ⟨m,d,hp,hc⟩ := hm T hD
  obtain ⟨q,c,B,r,L',h₀,hq⟩ := hc.interval hf hb S.soft hg hd hp ht.1
  exact (lt_irrefl T) ((ht.2 T ht.1).mp ⟨q,c,B,r,L+1,L',h₀,hq⟩)

theorem index_exists (hk : 0 < κ) (hu : κ < 3) (hν : ν₀ ∈ Ioo (0:ℝ) 1) :
    ∃ j ∈ Ioo κ 3, ∃ π₁ : Powers κ ν₀ j, ∃ n : ℕ, 0 < n ∧ j ≤ π₁.η*n := by
  obtain ⟨j,hj,hj'⟩ := exists_between hu
  obtain ⟨π₁⟩ := powers hk hν (show j ∈ Ioo κ 3 from ⟨hj,hj'⟩)
  obtain ⟨n,hn⟩ := exists_nat_gt (j/π₁.η)
  refine ⟨j,⟨hj,hj'⟩,π₁,n,?_,?_⟩
  · exact_mod_cast (lt_trans (div_pos (hk.trans hj) π₁.position) hn)
  rw [mul_comm]
  exact ((div_lt_iff₀ π₁.position).mp hn).le

/-- The necessary weighted exponent depends only on γ and ν. The radius
at which both estimates in the trace are imposed may depend on tolerance. -/
theorem critical_obstruction (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (he : κ = -(γ+ν₀)) (hκ : 2 ≤ κ)
    (ht : FiniteLife b γ f T) :
    ∃ n : ℕ, 0 < n ∧ ¬ Kato.Trace (u T) κ n := by
  have hu : κ < 3 := by linarith [S.soft.1,hb.exponent.1]
  have hν : ν₀ < 1 := by linarith [S.soft.1]
  have hp : 0 < κ := by linarith
  obtain ⟨j,hj,π₁,n,hn,hn'⟩ := index_exists hp hu ⟨hb.exponent.1,hν⟩
  refine ⟨n,hn,fun h => exclude_interval hl hf hb hg hd he hp ⟨hj.1,hj.2.le⟩ ht ?_⟩
  exact regular_interval hl hb hν he hp hj.1 π₁ hn hn'
    (Kato.window hl hb hν hκ hu.le he ht.1 h)

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
