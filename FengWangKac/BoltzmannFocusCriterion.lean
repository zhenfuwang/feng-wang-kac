import FengWangKac.BoltzmannFocusDichotomy

/-! # A critical criterion with bounded coefficients and no prescribed smallness -/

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

/-- Bounded, possibly large, coefficients along arbitrarily small scales.
Neither the bound nor the set of scales is required to be uniform in time. -/
def Test (f : Velocity → ℝ) (κ : ℝ) (n : ℕ) : Prop :=
  ∃ B ≥ (0:ℝ), ∃ᶠ r in 𝓝[>] (0:ℝ), Budget f r κ B ∧ Light f r κ B n

theorem test_bounded (h : Test f κ n) (hf : Density f) (hk : 0 < κ) :
    Bounded f κ := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨B,hB,fun a ha => ?_⟩
  obtain ⟨r,hr,hh⟩ := (h.and_eventually (eventually_mem_set.mpr (Ioc_mem_nhdsGT ha))).exists
  exact increase hf hk hh.1 hh.2 hr.1

theorem test_prevents_escape (h : Test f κ (n+1)) : ¬ Escape f κ n := by
  obtain ⟨B,hB,h⟩ := h
  rintro ⟨ε,hε,he⟩
  obtain ⟨r,hr,hr',x,hx,hx'⟩ := (h.and_eventually
    ((eventually_mem_set.mpr (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).and
      (he (B/ε) (by positivity)))).exists
  have hh := hr.2 x
  rw [pow_succ,mul_right_comm] at hh
  have hc := (div_lt_iff₀ hε).mp hx
  have hk := Real.rpow_pos_of_pos (mem_Ioi.mp hr') κ
  have hw := mul_lt_mul_of_pos_right hx' (show 0 < 1+‖x‖ by positivity)
  linarith only [hw,hh,mul_lt_mul_of_pos_right hc hk,mul_pos hε hk]

theorem trace_of_test (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hk : 2 ≤ κ) (he : κ = -(γ+ν₀)) (ht : 0 < T)
    (h : Test (u T) κ (n+1)) : Trace (u T) κ n := by
  by_contra hh
  exact test_prevents_escape h (escape hl hb hk he ht
    (test_bounded h (hl.density _ ht.le) (by linarith)) hh)

theorem test_of_power (hl : S.Limit φ u) (ht : 0 ≤ t) (h : CapMass.Growth (u t) 0 K m)
    (hk : 0 < κ) (hm : κ < m) (n : ℕ) : Test (u t) κ n := by
  have h' : CapMass.Growth (u t) 0 (max K 1) m := fun r hr hr' hu =>
    (h r hr hr' hu).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hK := le_max_right K (1:ℝ)
  have hb := CapMass.budget_pos hK hm
  refine ⟨_,hb.le,Eventually.frequently ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,h'.light hl ht hk hm n hb] with r hr hh
  refine ⟨fun x => ?_,hh⟩
  have hd := hl.density _ ht
  have hw : CapMass.Growth (u t) r (max K 1) m := fun _ hs _ => h' _ hs hs.le
  exact ((hw.ball hd hK (hk.trans hm) x).full_cut hd (by linarith) hk hm hr.1 hr.2).le

theorem test_iff (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (he : κ = -(γ+ν₀)) (hκ : 2 ≤ κ) :
    (∀ t > 0, ∀ n : ℕ, Test (u t) κ n) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  constructor
  · exact fun h => CapMass.global_of_trace hl hf hb hg hd he hκ (fun t ht n _ =>
      trace_of_test hl hb hκ he ht (h t ht (n+1)))
  intro h t ht n
  obtain ⟨M,hM⟩ := (CapMass.slice_iff hl hf hb hg hd he hκ).mpr h t ht
  have h' := CapMass.of_bounded (hl.density t ht.le)
    (hM.mono fun _ hv => hv.trans (le_max_left M 0)) (le_max_right M 0) (le_refl 3)
  exact test_of_power hl ht.le h' (by linarith) (by linarith [S.soft.1,hb.exponent.1]) n

end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
