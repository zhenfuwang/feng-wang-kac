import FengWangKac.BoltzmannCapMassSingular
import FengWangKac.BoltzmannTerminalAlternative

/-! # Single-time criteria for global classical solvability and all quantitative conclusions -/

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

/-- A critical trace at every positive time suffices. The bound on the
truncated potential, the selected radii and the mass modulus are allowed
to depend on the time with no uniformity requirement. -/
theorem global_of_trace (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (he : κ = -(γ+ν₀)) (hκ : 2 ≤ κ)
    (hh : ∀ t > 0, ∀ n : ℕ, 0 < n → Kato.Trace (u t) κ n) :
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  rcases lifespan hf hb S.soft with he'|⟨T,hT⟩
  · apply hl.global_of_ceilings hf hb hg hd
    intro T hT
    obtain ⟨q,_,K,_,_,_,hi,hq⟩ := he' T hT
    refine ⟨K,?_⟩
    unfold Ceiling
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    filter_upwards [hl.agreement hq hi ht] with v hv
    exact hv.trans_le ((hq.slice _ ht).bounds.upper_const _)
  obtain ⟨n,hn,h⟩ := critical_obstruction hl hf hb hg hd he hκ hT
  exact (h (hh T hT.1 n hn)).elim

/-- Unlike a spacetime bound, this hypothesis tests one time at a time,
including every exceptional time, without prescribing an integrable
envelope. -/
theorem slice_iff (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (he : κ = -(γ+ν₀)) (hκ : 2 ≤ κ) :
    (∀ t > 0, ∃ M, ∀ᵐ v, u t v ≤ M) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  constructor
  · intro h
    apply global_of_trace hl hf hb hg hd he hκ
    intro t ht n _
    obtain ⟨M,hM⟩ := h t ht
    have h' := of_bounded (hl.density t ht.le) (hM.mono fun _ hv => hv.trans (le_max_left M 0))
      (le_max_right M 0) (le_refl 3)
    exact h'.trace hl ht.le (by linarith) (by linarith [S.soft.1,hb.exponent.1]) n
  rintro ⟨q,_,hq,hu⟩ t ht
  obtain ⟨c,K,r,B,hq'⟩ := hq.solution t ht.le
  exact ⟨K,(hu t ht.le).mono fun v hv =>
    hv.trans_le ((hq'.slice _ (right_mem_Icc.mpr ht.le)).bounds.upper_const v)⟩

theorem trace_iff (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (he : κ = -(γ+ν₀)) (hκ : 2 ≤ κ) :
    (∀ t > 0, ∀ n : ℕ, 0 < n → Kato.Trace (u t) κ n) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  refine ⟨global_of_trace hl hf hb hg hd he hκ,fun h t ht n _ => ?_⟩
  obtain ⟨M,hM⟩ := (slice_iff hl hf hb hg hd he hκ).mpr h t ht
  have h' := of_bounded (hl.density t ht.le) (hM.mono fun _ hv => hv.trans (le_max_left M 0))
    (le_max_right M 0) (le_refl 3)
  exact h'.trace hl ht.le (by linarith) (by linarith [S.soft.1,hb.exponent.1]) n

theorem mass_iff (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (he : κ = -(γ+ν₀)) (hκ : 2 ≤ κ) :
    (∀ t > 0, ∃ m > κ, ∃ K : ℝ, ∀ r ∈ Ioc (0:ℝ) 1, ∀ x : Velocity,
      (∫ v in closedBall x r, u t v) ≤ K*r^m) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  constructor
  · intro h
    apply global_of_trace hl hf hb hg hd he hκ
    intro t ht n _
    obtain ⟨m,hm,K,hK⟩ := h t ht
    have hw : Growth (u t) 0 K m := fun r hr _ hu =>
      peak_le fun x => (sample_ball (hl.density _ ht.le) hr x).trans (hK r ⟨hr,hu⟩ x)
    exact hw.trace hl ht.le (by linarith) hm n
  intro h t ht
  obtain ⟨M,hM⟩ := (slice_iff hl hf hb hg hd he hκ).mpr h t ht
  have hf' := hl.density t ht.le
  have h' := of_bounded hf' (hM.mono fun _ hv => hv.trans (le_max_left M 0))
    (le_max_right M 0) (le_refl 3)
  refine ⟨3,by linarith [S.soft.1,hb.exponent.1],128*(π*4/3*max M 0),fun r hr x => ?_⟩
  exact (peak_ball hf' hr.1 x).trans ((mul_le_mul_of_nonneg_left
    (h' _ hr.1 hr.1.le hr.2) (by norm_num : (0:ℝ) ≤ 128)).trans_eq (mul_assoc _ _ _).symm)

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
