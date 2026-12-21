import at.forsyte.apalache.tla.Tool;
import java.io.*;

/** Apalache's typecheck on each module a line of standard input names, in one JVM: its output, then a line "EXIT status". */
public class ApalacheLoop {
    public static void main(String[] args) throws IOException {
        BufferedReader in = new BufferedReader(new InputStreamReader(System.in));
        for (String path; (path = in.readLine()) != null; ) {
            String out = new File(path).getParent() + "/out";
            int code;
            try {
                code = Tool.run(new String[] {"typecheck", "--out-dir=" + out, path});
            } catch (Throwable e) {
                System.out.println(e);
                code = 255;
            }
            System.out.println("EXIT " + code);
            System.out.flush();
        }
    }
}
