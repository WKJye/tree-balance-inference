# Read the enumeration itself so the graphic follows the chosen tests and alternatives.
raw <- system2("python3", c("-B", "computation/E07-5/score_hypotheses.py"), stdout=TRUE)
cases <- raw[startsWith(raw, "case ")]
extract <- function(line) as.numeric(strsplit(line, " +")[[1]][c(4,6,8,10)])
power <- t(vapply(cases, extract, numeric(4)))
pdf("manuscript/figures/composite-power.pdf", width=6, height=2.85, useDingbats=FALSE)
par(mar=c(3.45,3.65,.6,.5), mgp=c(2,.65,0), las=1)
plot(c(.7,4.3),c(0,1),type="n",xlab="",ylab="Rejection probability",xaxt="n",bty="l")
axis(1,1:4,labels=expression(B["*"],J^1,J^{1*c},{}^1*J[N]))
abline(h=power[1,1],col="#888888",lty=3)
points((1:4)-.08,power[2,],pch=16,col="#076c68")
points((1:4)+.08,power[3,],pch=17,col="#8b4524")
legend("top", inset=c(0,.09), legend=c("Leaf redistribution","Root enrichment"),
       pch=c(16,17),col=c("#076c68","#8b4524"),bty="n",cex=.78)
invisible(dev.off())
