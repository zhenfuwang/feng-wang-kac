import FengWangKac.BoltzmannHSEbiBoot

/-! # Short forward propagation of local mass control from a bounded slice -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior

def UniformGrowth (u : ℝ → Velocity → ℝ) (X α M t τ : ℝ) : Prop :=
  ∀ a ∈ Icc t τ, ∀ x, ‖x‖ ≤ X → BallGrowth (u a) x 0 M α

theorem forward (H₀ : Setup u ν₀ (X+1) T) (hX : 1 ≤ X)
    (h : Powers ν₀ α δ) (hC : 0 ≤ C)
    (ht : 0 ≤ t) (hT : t < T) (hb : LocalBound (u t) (X+2) C) :
    ∃ M ≥ (1:ℝ), ∃ τ ∈ Ioc t T, ∀ r > (0:ℝ), BoundedAt u X δ α M t τ r := by
  obtain ⟨M,hM,hm,hi⟩ := start_watch hb (H₀.path.density _ ht) hX hC h H₀.B
  obtain ⟨R,hR,hR'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (forward_step H₀ hX h hM)
  obtain ⟨τ,hτ,h₀⟩ := base_window H₀.path hX h.good.1 hR (by linarith : 0 < M)
    ht hT hi
  have h₁ : ∀ r ∈ Ioc 0 R, (∀ a ∈ Icc t τ, Coarse (u a) X δ α M r) →
      BoundedAt u X δ α M t τ r := by
    intro r hr hh a ha
    exact hR' hr t ⟨ht,hT.le⟩ a ⟨ha.1,ha.2.trans hτ.2⟩ (hi _ hr.1)
      (fun s hs => hh s ⟨hs.1,hs.2.trans ha.2⟩)
  refine ⟨M,by linarith,τ,hτ,fun r hr => ?_⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (R/r) (by norm_num : 1 < (2:ℝ))
  exact iteration h₀ h₁ hr n ((div_lt_iff₀ hr).mp hn).le

theorem growth_forward (H₀ : Setup u ν₀ (X+1) T) (hX : 1 ≤ X)
    (hα : α₀ ∈ Ioo (0:ℝ) 3) (hC : 0 ≤ C)
    (ht : 0 ≤ t) (hT : t < T) (hb : LocalBound (u t) (X+2) C) :
    ∃ M ≥ (1:ℝ), ∃ τ ∈ Ioc t T, UniformGrowth u (X-1) α₀ M t τ := by
  obtain ⟨α,ha,δ,h⟩ := choose_powers H₀.power_pos H₀.small hα.2
  obtain ⟨M,hM,τ,hτ,he⟩ := forward H₀ hX h hC ht hT hb
  have hh : 1 ≤ 2*M*2^α := one_le_mul_of_one_le_of_one_le
    (by linarith) (Real.one_le_rpow (by norm_num) h.good.1.le)
  refine ⟨_,hh,τ,hτ,?_⟩
  intro a haa x hx r hr _
  have hf := H₀.path.density a (ht.trans haa.1)
  rcases le_total 1 r with hu|hu
  · exact ((setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)).trans_eq
      hf.mass).trans (one_le_mul_of_one_le_of_one_le hh (Real.one_le_rpow hu hα.1.le))
  have hi := (watch_untaper hf hX hr x δ).trans (mul_le_mul_of_nonneg_left
    (he _ (by positivity : 0 < 2*r) _ haa) (by norm_num))
  have h₀ := rim_lower (by positivity : 0 < 2*r) X δ
  rw [gate,loc_one (by linarith : ‖x‖ ≤ rim X δ (2*r)-1),one_pow,one_mul,
    Real.mul_rpow (by norm_num) hr.le] at hi
  exact hi.trans (le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hu ha.le)
      (by positivity)))

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
