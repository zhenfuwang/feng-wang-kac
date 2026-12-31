import FengWangKac.BoltzmannHSUsIntegral

/-! # Extending the high-peak inequality to every maximum on finite strips -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial.Peaks
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

variable {Λ : ℝ}
variable {W : ℝ → ℝ} {paths : ℕ → ℝ → Velocity → ℝ}
variable {H J : ℝ → ℝ} {d₁ d₂ P₀ : ℝ} {E : Set ℝ}
variable {t : ℝ}
variable {fees : ℕ → ℝ → ℝ} {F : Finset ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
open Viscosity
variable {Y₀ κ : ℝ}
theorem extend (hf : PositiveDensity f) (hM : 0 < M) (hc : 0 < c) (h₀ : c ≤ f 0)
    (hP : 0 < P) (hα : 0 < α) (hp : 0 < p) (hq : p < q) (hG : 0 < G)
    (hd : Drift b γ p q G M f)
    (hs : ∀ v, (∀ w, f w ≤ f v) → softQ b γ f v ≤ P * f v^(1+α)) :
    Drift b γ p q (G+(P*M^(1+α)+M^(1+q))/c^(1+p)) 0 f := by
  let K := (P*M^(1+α)+M^(1+q))/c^(1+p)
  have hK : 0 ≤ K := by unfold K; positivity
  have hJ := Fisher.Center.diss_nonneg b γ hf
  intro v hv _
  have hx := hf.pos v
  change _ ≤ (G+K)*(1+Fisher.Center.diss b γ f)*f v^(1+p)-f v^(1+q)
  rcases le_total M (f v) with h|h
  · exact (hd v hv h).trans (by gcongr; exact le_add_of_nonneg_right hK)
  have hj : K ≤ (G+K)*(1+Fisher.Center.diss b γ f) :=
    (le_add_of_nonneg_left hG.le).trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right hJ))
  have hq' := hp.trans hq
  rw [le_sub_iff_add_le]
  calc
    _ ≤ P*M^(1+α)+M^(1+q) := (add_le_add (hs v hv) le_rfl).trans (by gcongr)
    _ = K*c^(1+p) := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := by
      have ht := h₀.trans (hv 0)
      gcongr

theorem full_drift (H : Balance γ ν₀ σ k) (hp : σ*k < p) (hq : p < q) (hu : q < ν₀*k)
    (hb : PowerAngles b β ν₀ (π/2) l D) (S : Scheme b γ f) (hT : 0 ≤ T) :
    ∃ G > (0:ℝ), ∀ n, ∀ t ∈ Icc 0 T,
      Drift (S.law n) (exponent γ n) p q G 0 (S.path n t) := by
  obtain ⟨G,hG,M,hM,hd⟩ := scheme_drift H hp hq hu hb S
  obtain ⟨c,hc,A,_,hh⟩ := scheme_floor S hT
  have hα : 0 < -(γ+2) := by linarith [S.below]
  obtain ⟨P,hP,hs⟩ := Smoothing.scheme_slope S hT hα (by ring)
  have hM' := one_pos.trans_le hM
  have hp' := (mul_pos H.positive H.exponent).trans hp
  refine ⟨G+(P*M^(1+ -(γ+2))+M^(1+q))/c^(1+p),by positivity,fun n t ht => ?_⟩
  exact extend (S.positive n ht.1) hM' hc (by simpa [bell] using hh n t ht 0)
    hP hα hp' hq hG (hd n t ht.1) (hs n t ht)

end FengWangKac.Boltzmann.Continuation.Partial.Peaks
