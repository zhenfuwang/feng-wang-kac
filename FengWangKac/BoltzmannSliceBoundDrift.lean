import FengWangKac.BoltzmannSliceBoundTransfer

/-! # A uniform linear upper bound on the peak drift below each stopping height -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace SliceBound

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Relaxation Fisher.LocalCap
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}

theorem drift (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : γ + κ = -ν₀) (hk : 0 < κ) (hj : j ∈ Ioo κ 3) (hK : 0 < K) :
    ∃ m, ∃ d > (0:ℝ), ∀ M ≥ (0:ℝ), ∃ δ > (0:ℝ),
      ∀ n t, 0 ≤ t → ∀ g, Density g → velocityL1 (S.path n t) g ≤ δ →
      CapMass.Growth g 0 K j → ∀ v, (∀ w, S.path n t w ≤ S.path n t v) →
      m ≤ S.path n t v → S.path n t v ≤ M →
      softQ (S.law n) (exponent γ n) (S.path n t) v < d*S.path n t v := by
  obtain ⟨W,_,hw⟩ := S.moments 2
  obtain ⟨R,U,h⟩ := cuts W (Fisher.cubicCap f)
  let Y := b.betaTwo+S.extra.betaTwo
  have hy : 0 < Y := add_pos b.second_pos S.extra.second_pos
  obtain ⟨d,ε,hd,hε,hp,hc⟩ := parameters hb.exponent.1 hb.lower_pos h.radius hy γ κ
  obtain ⟨s₀,hs,hs'⟩ := weighted S hj.1 (by positivity : 0 < 128*(K+1)) hε
  have hu := hj.1.trans hj.2
  obtain ⟨m,hm⟩ := Morrey.scale hk hu hd hs h.radius
  refine ⟨m,2*((s₀/2)^γ+1)*Y+1,by positivity,fun M hM => ?_⟩
  obtain ⟨δ,hδ,hδ'⟩ := transfer hK ⟨hk.trans hj.1,hj.2⟩ hM
  refine ⟨δ,hδ,?_⟩
  intro n t ht g hg hl hg' v hv hm' hM'
  obtain ⟨_,_,_,_,_,hf⟩ := S.slice n ht
  have hn := hf.density.pos v
  obtain ⟨r,hr,ha,ht',hr'⟩ := hm _ _ (bracket_ge_one v) hn hm'
  have hmass := hs' n t ht v (hδ' (S.densities n ht) hg hl
    (fun y => (hv y).trans hM') hg' v)
  exact (peak (Dominates.of_scheme S n) hy h S.soft (S.kinetic n)
    (exponent_range S.below n).1.le hb hf hv
    ⟨weight_int hf (by decide : 0 < 2),hw n t ht⟩ (S.cubic n ht)
    hu.le he hε hp hc hs hmass hr ha ht' hr').trans_lt
      (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ one_pos) hn)

end SliceBound
end FengWangKac.Boltzmann.Continuation.Viscosity
