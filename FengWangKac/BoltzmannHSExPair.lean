import FengWangKac.BoltzmannHSExKernel

/-! # Reflected increments of polynomial approximations to Gaussian weights -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Exponential
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}

theorem cost_bound (hγ : VerySoft γ) (ha : 0 ≤ a) (hf : PositiveDensity f)
    (h : Relaxation.Order p X Y) (N : ℕ) :
    product f f p * ((poly N (a * ceiling (speed p) X Y) * speed p ^ (γ+2)) * X^2) ≤
      both (cost N a γ f) p := by
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (poly_ceiling hγ ha h.small.le h.le N _ (speed_nonneg p))
      (sq_nonneg X)) (product_pos hf p).le).trans ?_
  have hs : speed p.swap = speed p := by
    simp only [speed,relative,Prod.fst_swap,Prod.snd_swap]
    exact norm_sub_rev _ _
  rcases h.coords with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine le_trans (b := cost N a γ f p) ?_ (le_add_of_nonneg_right
      (cost_nonneg hf ha _ _ _))
    simp only [cost,partner,charged,weighted,product,bracket_sq,linearEnergy,Prod.mk.eta]
    exact le_of_eq (by ring)
  refine le_trans (b := cost N a γ f p.swap) ?_
    (le_add_of_nonneg_left (cost_nonneg hf ha _ _ _))
  simp only [cost,partner,charged,weighted,product,bracket_sq,linearEnergy,Prod.mk.eta,hs]
  simp only [Prod.fst_swap,Prod.snd_swap]
  exact le_of_eq (by ring)

/-- The constant and linear terms vanish in the collision increment. -/
def change (N : ℕ) (a : ℝ) (p : Pair) (σ : Direction) :=
  ∑ k ∈ Finset.range (N+1), term (k+2) a * mirrorSum (pairSum (power (k+2))) p σ

theorem change_bound (h : Relaxation.Order p X Y) (ha : 0 ≤ a) (N : ℕ) (σ : Direction) :
    change N a p σ ≤
      poly N (a * ceiling (speed p) X Y) * (2*a^2 * (speed p^2 * X^2 * width p σ)) := by
  rw [poly,Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => (mul_le_mul_of_nonneg_left (mirror_cap h k σ)
    (term_nonneg ha (k+2))).trans_eq ?_
  rw [term_mul]
  linear_combination
    (2 * (ceiling (speed p) X Y)^k * (speed p^2 * X^2 * width p σ)) * term_curvature k a

def majorant (N : ℕ) (a γ : ℝ) (f : Velocity → ℝ) (b : Angular) (e : Event) :=
  2 * a^2 * (both (cost N a γ f) e.1 * secondWeight b (cosine e.1 e.2))

theorem pair_bound (hf : PositiveDensity f) (hγ : VerySoft γ) (ha : 0 ≤ a)
    (b : Angular) (N : ℕ) (p : Pair) (σ : Direction) :
    product f f p * (full b γ (p,σ) * change N a p σ) ≤ majorant N a γ f b (p,σ) := by
  obtain ⟨X,Y,h⟩ : ∃ X Y, Relaxation.Order p X Y := by
    rcases le_total (bracket p.2) (bracket p.1) with hs|hs
    · exact ⟨_,_,hs,Or.inl ⟨rfl,rfl⟩⟩
    exact ⟨_,_,hs,Or.inr ⟨rfl,rfl⟩⟩
  have he : full b γ (p,σ) = speed p ^ γ * b (cosine p σ) := by
    by_cases hs : speed p = 0
    · have hn : γ ≠ 0 := by linarith only [hγ.2]
      simp [full,isotropic,hs,Real.zero_rpow hn]
    exact full_eq hs b γ σ
  have hp := (product_pos hf p).le
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (change_bound h ha N σ) ((full b γ).nonneg _)) hp).trans ?_
  have hw := width_nonneg p σ
  have hb := b.nonneg (cosine p σ)
  have hh := poly_pos (mul_nonneg ha (ceiling_nonneg (speed p) X Y)) N
  have hc := mul_le_mul_of_nonneg_left (cancel_speed γ (speed_nonneg p))
    (show 0 ≤ 2*a^2 * (b (cosine p σ) * width p σ) * product f f p *
      poly N (a * ceiling (speed p) X Y) * X^2 by positivity)
  have hd := mul_le_mul_of_nonneg_left (cost_bound hγ ha hf h N)
    (show 0 ≤ 2*a^2 * (b (cosine p σ) * width p σ) by positivity)
  rw [he,majorant]
  simp only [secondWeight]
  unfold width at *
  linarith only [hc,hd]

end FengWangKac.Boltzmann.Continuation.Exponential
