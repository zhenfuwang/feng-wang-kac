import FengWangKac.BoltzmannBalanceTailUniform

/-! # Eliminating the intermediate height and time parameters -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}

theorem choose_growth (hγ : VerySoft γ) (hν : 0 < ν₀) (hP : 3 < P)
    (hp : 0 < exponent γ P) (hq : 0 < Q) (hu : Q*ν₀ < P*(3+γ+ν₀)-3) :
    ∃ G₀, Range γ ν₀ P G₀ ∧ Q*timePower γ P G₀ < G₀ := by
  let H := 3+γ+ν₀
  have hh : 0 < H := by unfold H; linarith only [hγ.1,hν]
  let G := P-3/H
  have ha : (P-G)*H = 3 := by unfold G; field_simp; ring
  have hb : timePower γ P G*H = ν₀ := by
    unfold timePower exponent HighTail.index
    calc
      _ = H-(P-G)*H*(1+γ/3) := by ring
      _ = _ := by rw [ha]; unfold H; ring
  have he : G*H = P*(3+γ+ν₀)-3 := by change G*H = P*H-3; linarith only [ha]
  have hg : 0 < G := pos_of_mul_pos_left
    (he.symm ▸ (mul_pos hq hν).trans hu : 0 < G*H) hh.le
  have hm : Q*timePower γ P G < G := by
    apply lt_of_mul_lt_mul_right _ hh.le
    rwa [mul_assoc,hb,he]
  have hc : Continuous (fun g => g-Q*timePower γ P g) := by
    unfold timePower
    fun_prop
  have hd : ∀ᶠ g in 𝓝[<] G, 0 < g-Q*timePower γ P g :=
    (hc.continuousWithinAt (x := G) (s := Iio G)).tendsto.eventually
      (lt_mem_nhds (sub_pos.mpr hm))
  have hz : ∀ᶠ g in 𝓝[<] G, 0 < g := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hg)
  obtain ⟨g,hg',hg₀,hg₁⟩ := (hd.and (hz.and eventually_mem_nhdsWithin)).exists
  refine ⟨g,⟨hP,hp,hg₀,?_⟩,sub_pos.mp hg'⟩
  exact ha.symm.trans_lt (mul_lt_mul_of_pos_right
    (sub_lt_sub_left (show g < G from hg₁) P) hh)

theorem Range.scale (h : Range γ ν₀ P G₀) (hγ : VerySoft γ)
    (hq : 0 < Q) (hu : Q*timePower γ P G₀ < G₀) :
    ∃ a > (0:ℝ), Q < a*G₀ ∧ a*timePower γ P G₀ < 1 := by
  have ht := h.positive hγ
  obtain ⟨a,ha,hb⟩ := exists_between
    (show Q/G₀ < 1/timePower γ P G₀ from
      (div_lt_div_iff₀ h.growth ht).mpr (by simpa only [one_mul] using hu))
  exact ⟨a,(div_pos hq h.growth).trans ha,(div_lt_iff₀ h.growth).mp ha,
    (lt_div_iff₀ ht).mp hb⟩

end BalanceTail
end FengWangKac.Boltzmann.Continuation.Viscosity
